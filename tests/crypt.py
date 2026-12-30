"""Troca de chaves, dados cifrados e assinaturas entre dois servidores (um RSQL e um Firebird, ou dois RSQL).
Uso: crypt.py PORTA BANCO PORTA2 BANCO2 [REPETIÇÕES] (senha em ISC_PASSWORD, padrão masterkey)"""
import os, random, sys
import firebirdsql as fb

pw = os.environ.get('ISC_PASSWORD', 'masterkey')
srv = [fb.create_database(host='127.0.0.1', port=int(p), database=d, user='sysdba', password=pw, charset='UTF8') for p, d in (sys.argv[1:3], sys.argv[3:5])]
rounds = int(sys.argv[5]) if len(sys.argv) > 5 else 3
rnd, bad, n = random.Random(1), [], 0
h = lambda b: "x'" + b.hex() + "'"

def ask(s, e):
    c = srv[s].cursor()
    try:
        c.execute(f'select {e} from rdb$database')
        r = c.fetchone()[0]
        return bytes(r) if isinstance(r, (bytes, bytearray)) else r
    except fb.Error as x:
        return 'erro: ' + str(x).split('\n')[0]

def same(what, a, b):
    global n
    n += 1
    if a != b: bad.append((what, a, b))

BLOCK = {'AES': (16, [16, 24, 32]), 'ANUBIS': (16, range(16, 41, 4)), 'BLOWFISH': (8, range(8, 57)), 'KHAZAD': (8, [16]), 'RC5': (8, range(8, 129)),
         'RC6': (16, range(8, 129)), '"SAFER+"': (16, [16, 24, 32]), 'TWOFISH': (16, [16, 24, 32]), 'XTEA': (8, [16])}
rb = lambda k: rnd.randbytes(k)
for _ in range(rounds):
    for alg, (bs, keys) in BLOCK.items():
        for mode in ('ECB', 'CBC', 'CFB', 'OFB', 'CTR'):
            d = rb(rnd.randint(1, 9) * bs if mode in ('ECB', 'CBC') else rnd.randint(1, 200))
            k = f'{alg} mode {mode} key {h(rb(rnd.choice(list(keys))))}'
            if mode != 'ECB': k += f' iv {h(rnd.choice([rb(bs), bytes([255]) * bs]))}'
            if mode == 'CTR': k += rnd.choice(['', ' ctr_big_endian', ' ctr_little_endian']) + rnd.choice(['', f' ctr_length {rnd.randint(0, 8)}'])
            a, b = (ask(s, f'encrypt({h(d)} using {k})') for s in (0, 1))
            same(k, a, b)
            if isinstance(a, bytes): same('volta ' + k, ask(rnd.randint(0, 1), f'decrypt({h(a)} using {k})'), d)
    for k in (f'rc4 key {h(rb(rnd.randint(5, 300)))}',
              f'chacha20 key {h(rb(rnd.choice([16, 32])))} iv {h(rb(rnd.choice([8, 12])))} counter {rnd.randint(0, 2**31)}',
              f'sober128 key {h(rb(4 * rnd.randint(1, 12)))} iv {h(rb(4 * rnd.randint(1, 5)))}'):
        d = rb(rnd.randint(1, 300))
        a, b = (ask(s, f'encrypt({h(d)} using {k})') for s in (0, 1))
        same(k, a, b); same('volta ' + k, ask(0, f'decrypt({h(a)} using {k})'), d)

for r in range(rounds):
    for size in (127, 128, 129, 192, 256):
        s, o = r % 2, 1 - r % 2
        priv = ask(s, f'rsa_private({size})')
        pub = ask(o, f'rsa_public({h(priv)})')
        same('pública', pub, ask(s, f'rsa_public({h(priv)})'))
        for hsh in ('md5', 'sha1', 'sha256', 'sha512'):
            for pad in ('', ' pkcs_1_5'):
                room = len(ask(s, f"rsa_encrypt('a' key {h(pub)} hash md5)")) - (11 if pad else 2 * {'md5': 16, 'sha1': 20, 'sha256': 32, 'sha512': 64}[hsh] + 2)
                room = min(room, 117)  # com 2048 bits, o Firebird não decifra nem o que ele mesmo cifrou perto do limite
                for x, y in ((s, o), (o, s)):
                    if room > 0:
                        d, l = rb(rnd.randint(1, room)), rnd.choice(['', f' lparam {h(rb(5))}'])
                        c = ask(x, f'rsa_encrypt({h(d)} key {h(pub)}{l} hash {hsh}{pad})')
                        same(f'RSA {size} {hsh}{pad}', ask(y, f'rsa_decrypt({h(c)} key {h(priv)}{l} hash {hsh}{pad})') if isinstance(c, bytes) else c, d)
                    m, sl = rb(rnd.randint(1, 64)), rnd.choice(['', f' salt_length {rnd.randint(0, 40)}'])
                    g = ask(x, f'rsa_sign_hash({h(m)} key {h(priv)} hash {hsh}{sl}{pad})')
                    if isinstance(g, bytes):
                        v = f'signature {h(g)} key {h(pub)} hash {hsh}{sl}{pad})'
                        same(f'assinatura {size} {hsh}{sl}{pad}', ask(y, f'rsa_verify_hash({h(m)} {v}'), True)
                        same('adulterada', ask(y, f"rsa_verify_hash({h(m + b'x')} {v}"), False)
                    else: same('erro ao assinar', ask(y, f'rsa_sign_hash({h(m)} key {h(priv)} hash {hsh}{sl}{pad})'), g)
print(f'{n} comparações, {len(bad)} diferenças')
for b in bad[:20]: print(' ', *[str(x)[:200] for x in b], sep='\n    ')
[c.close() for c in srv]
sys.exit(1 if bad else 0)
