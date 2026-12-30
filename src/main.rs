//! `rsqld`: executável do servidor RSQL.

use rsql::sec::Security;
use rsql::server::{Config, Server};
use std::net::TcpListener;
use std::path::PathBuf;

const HELP: &str = "\
RSQL: servidor SQL compatível com o Firebird 5

Uso: rsqld [opções]

  --listen ENDEREÇO     endereço de escuta (padrão 127.0.0.1)
  --port PORTA          porta TCP (padrão 3050)
  --data DIRETÓRIO      diretório dos bancos com caminho relativo e dos usuários (padrão ./data)
  --restrict            só permite bancos dentro do diretório de dados
  --external-dir DIR    permite tabelas externas com arquivos nesse diretório (pode ser repetida)
  --require-crypt       recusa clientes sem cifra na conexão
  --cache MB            memória para dados lidos do disco (padrão 512)
  --tx-memory MB        limite das mudanças ainda não confirmadas, que ficam em memória
                        (padrão: conforme a memória da máquina)
  --no-mapping          ignora os mapeamentos de usuários (para recuperar o acesso)
  --no-sync             não espera o disco no commit (mais rápido, pode perder dados em queda de energia)
  --trace               mostra cada pacote recebido, para diagnóstico (inclui valores de parâmetros)
  --set-password        define a senha do SYSDBA, lida de RSQL_PASSWORD, e sai
  --restore FBK BANCO   cria um banco a partir de uma cópia do gbak do Firebird, sem abrir a porta, e sai
  --backup BANCO FBK    grava uma cópia para o gbak do Firebird e sai; o que não couber nela vai em
                        FBK.sql, para rodar depois de restaurar
  --script              com --backup, põe visões, rotinas, gatilhos e expressões sempre em FBK.sql
  --help                mostra esta ajuda

Na primeira execução a senha do SYSDBA vem da variável RSQL_PASSWORD. Sem ela, uma
senha aleatória é gerada e mostrada uma única vez.
";

fn fail(m: impl std::fmt::Display) -> ! {
    eprintln!("rsqld: {m}");
    std::process::exit(1)
}

fn main() {
    let (mut listen, mut port, mut data) = ("127.0.0.1".to_string(), 3050u16, PathBuf::from("data"));
    let (mut restrict, mut crypt, mut sync, mut set, mut trace) = (false, false, true, false, false);
    let mut external: Vec<PathBuf> = vec![];
    let mut no_mapping = false;
    let mut restore: Option<(String, String)> = None;
    let mut backup: Option<(String, String)> = None;
    let mut script = false;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut val = || args.next().unwrap_or_else(|| fail(format!("falta o valor de {a}")));
        match a.as_str() {
            "--listen" => listen = val(),
            "--port" | "-p" => port = val().parse().unwrap_or_else(|_| fail("porta inválida")),
            "--data" => data = val().into(),
            "--restrict" => restrict = true,
            "--external-dir" => external.push(PathBuf::from(val())),
            "--require-crypt" => crypt = true,
            "--cache" => {
                let mb: usize = val().parse().unwrap_or_else(|_| fail("valor inválido para --cache"));
                rsql::disk::set_cache(mb.saturating_mul(1 << 20));
            }
            "--tx-memory" => {
                let mb: usize = val().parse().unwrap_or_else(|_| fail("valor inválido para --tx-memory"));
                rsql::disk::set_tx_memory(mb.saturating_mul(1 << 20));
            }
            "--no-sync" => sync = false,
            "--no-mapping" => no_mapping = true,
            "--trace" => trace = true,
            "--set-password" => set = true,
            "--backup" => backup = Some((val(), val())),
            "--script" => script = true,
            "--restore" => restore = Some((val(), val())),
            "--help" | "-h" => {
                print!("{HELP}");
                return;
            }
            "--version" | "-V" => {
                println!("rsqld {}", env!("CARGO_PKG_VERSION"));
                return;
            }
            _ => fail(format!("opção desconhecida: {a}\n\n{HELP}")),
        }
    }
    if let Err(e) = std::fs::create_dir_all(&data) {
        fail(format!("{}: {e}", data.display()));
    }
    for d in &mut external {
        *d = d.canonicalize().unwrap_or_else(|e| fail(format!("--external-dir {}: {e}", d.display())));
        // Quem pode criar tabelas leria e alteraria os bancos e o arquivo de usuários.
        if data.canonicalize().is_ok_and(|p| p.starts_with(&*d) || d.starts_with(p)) {
            fail("--external-dir não pode conter o diretório de dados nem estar dentro dele");
        }
    }
    let mut sec = Security::open(&data.join("security.json")).unwrap_or_else(|e| fail(format!("security.json: {e}")));
    sec.no_mapping = no_mapping;
    let given = std::env::var("RSQL_PASSWORD").ok().filter(|p| !p.is_empty());
    if set || sec.get("SYSDBA").is_none() {
        let pw = match given {
            Some(p) => p,
            None if set => fail("defina RSQL_PASSWORD com a nova senha"),
            None => {
                let p: String = rsql::srp::random(12).iter().map(|b| format!("{b:02x}")).collect();
                eprintln!("Senha gerada para o SYSDBA: {p}");
                p
            }
        };
        if let Err(e) = sec.set_password("SYSDBA", &pw) {
            fail(e);
        }
    }
    if set {
        return;
    }
    // As cópias são relativas ao diretório atual; os bancos, ao diretório de dados, como numa conexão.
    let abs = |p: &str| std::path::absolute(p).unwrap_or_else(|e| fail(format!("{p}: {e}"))).display().to_string();
    if let Some((from, to)) = backup {
        let srv = Server::new(Config { data_dir: data, restrict: false, external, sync, require_crypt: crypt, trace }, sec);
        match srv.export(&from, &abs(&to), false, script, "SYSDBA") {
            Ok(log) => print!("{log}"),
            Err(e) => fail(e.message()),
        }
        return;
    }
    if let Some((from, to)) = restore {
        let srv = Server::new(Config { data_dir: data, restrict: false, external, sync, require_crypt: crypt, trace }, sec);
        match srv.restore(&abs(&from), &to, &Default::default(), "SYSDBA") {
            Ok((db, log)) => {
                print!("{log}");
                println!("{}", db.path.display());
                db.close().unwrap_or_else(|e| fail(e.message()));
                db.shutdown();
            }
            Err(e) => fail(e.message()),
        }
        return;
    }
    let l = TcpListener::bind((listen.as_str(), port)).unwrap_or_else(|e| fail(format!("{listen}:{port}: {e}")));
    eprintln!("rsqld {} em {listen}:{port}, dados em {}", env!("CARGO_PKG_VERSION"), data.display());
    let srv = Server::new(Config { data_dir: data, restrict, external, sync, require_crypt: crypt, trace }, sec);
    srv.serve(l);
}
