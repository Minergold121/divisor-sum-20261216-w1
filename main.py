import os
from math import gcd, isqrt, prod

SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
         61, 67, 71, 73, 79, 83, 89, 97)
PRIMORIAL = prod(SMALL)
# lcm(1..2000) and lcm(1..8000)//lcm(1..2000): Pollard p-1 stage exponents,
# evaluated with the C-implemented pow() between Brent phases.
PM1_E1 = 0x29cc98f1d1fbce21a00e13ac869ef78b6a4b32f0b371ea76dde82725a850ddd0bbdb685b0958fd0a73c26f1c9831d4f6076216deab73d583ce51fe81211dbede765b6a3d624680e19cb123b58584f190ea85b0e4ea8cc33c11192ff3e2ef726ca135307e6e6fb3b3b44ec3eaea990eb4ba036149aabb72915304d4755161dd21b03198bc05d0b916de7a8c687328f07842fcaaab61af9a1d966b7d0b815d50ca3d560ced8259bb0dfde9c908d005b9dd4e5d9275052296d8c14c753cabbf52769242c2de26043e2c544e72862409c10a26c5f8bf19d93347099741b6bd43677ae51c73f18f509c613d574d168628e8a6ae2e49c797086aec2576833eee8655cd61bad27a55245fa436c63095cab87bf4afabc56c422563953f28f2cfa0e432da15780355bfc5a098ae55bb7d5becb4256005afe4fb4a96293d8e91342a17b34ffa12532ca6356ffde7dd57f6cba0a64d2f8f9752e2c4a5d24cab886f36a1318648054f2cb3ce5400
PM1_E2 = 0x3916eb67ad9fea339489410623391ec3b1772cd63577a4ff9c84ba9bdff6c8e0a6aa2d9f1e762d42c777a9422f6c4b51b96e9b964a10ae2b8acb93da517dcab2f05d41d21d0edadcf1774dc57334be2a80e498b3a86c92949d2b20b0ab619f7a863310d112ec05656fd0ec9818f75bd9159066012ec9110f5c7a0d8e3d3f22add5af2713eaa921a9278b1f1a12ea745b60929d7d3926a4cf86e5e3c4a0647e3c896d7640013f4cc043cf5652e5e2c8a0a7d81b63a53ca9aa8606336660539522517ccf0a99b372c6282d0f15d7f7fe6450aee3727dd512b5b3005455e0a1bd97d10ca8d6248407ab55f95909b07a126f8684b6b5067c525b76328675a8d16dd9c8cda2c4311c5d01606814589e9481b972d3600655f585eacb348bc928f629d40c8ff152ce64ba7abddf33096d5f35826b56a40a900251ada82382ec0752fc318b4db466f27342be74fff6827b5a608e4f278cb1a1bb9ec571f45ca0758e5073f30ac98c1577c13772bea8672005850b6006ed1a869095ddc4152621e59aa2f8566323823d4951c40520a130ca4982f8501fc4c7d58cab130dc31166f0cb1369cd58926f9e8348f664c017f012b7e334abe905769b03be2037515e0a650d00b28da4477d4e913372e68714fdd875922fb3f7828d3d8b6a0a30b1d3ee902c7f693f5e8b221486f758da419318b4daa3e0a2916fb3b33f209978e7a374ab080b88e00136f5f31af3090a52a3b5f99942ccffb6fadfd72f206a1474a8338fa3385d01d9f52c2c2d11758edff9c904e8674bba90c552c65bc0e21cd3757aaa7e4a151f6010535e6bea9c9df38f2e39762ef2045075426a16d46152226368081e7bc8a4932b8b40105a8e0f0feec53137b98cba38a9d2d3daad931ef4175c9f4f362d343143a7cfc7421e08f0b052f23d074e1e68957a9cc83f6c70f97233c4d95ab91330b2c60127629590ed29e7e9c4074eed83c1d9e9b76b174cfcf6439db077017988d34881816e70279e69ff7c4995b850298380736103db39b214420c989a4d85ef4623576f06f8b1012513611d496c3112dd7dde930d3e710a25b0dc1efee5044099da23040966609e16d14d55d2152ee0429bef62129a642e95cb81f4e1f979b78b2cbc57735014562b9bb7afe2685d009fc07cacbb1819d4d0caea3596ce53a1f7d2c51d220763bf7e6d85634eab75873c8fea500f50f48495f0e7a62f1369849bf6a7e1e2a317aa29a014e9f92286ba79ed6505ea0fdd7535076a164c291e7850113facf571d5091c75fc6dd1dfb60f6e67e5087447c1a7051cdc7a362b7c539ba85e963351b0033277701d1d1e164cbc5298fedddd3a8681cdda74f3b9d3b1ea37f0c8599fc7968c646944f0cb3024c20be89b281c4543cb3ecad1594ccb528b41686918ebf6d538eba1e0c80a45ebcd78726e1c7530a9deb4ebeaf683cd094e3030e1ed41c0d67e028d82a79be11e94a90fe8e5e3f43d73e6e9ece621ff8e9ff6fac7ec85cf5d1bbda10042a17cc1ec868bb6902034

def is_prime(n):
    # Deterministic Miller-Rabin: fewer bases below the published
    # strong-pseudoprime thresholds, the 7-base set for < 2^64 above them.
    if n < 3215031751:
        bases = (2, 3, 5, 7)
    elif n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    elif n < 3474749660383:
        bases = (2, 3, 5, 7, 11, 13)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    nm1 = n - 1
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == nm1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == nm1:
                break
        else:
            return False
    return True


def pollard(n):
    # Brent's rho with batched gcd, interleaved with Pollard p-1 stages:
    # easy factors fall to rho before any p-1 work is spent, and the p-1
    # stages (C-speed pow) catch smooth p-1 factors rho would crawl on.
    stage = 0
    a1 = 0
    c = 3 + (n >> 33) % 89
    while True:
        y = 2
        r = 1
        q = 1
        g = 1
        x = ys = 0
        while g == 1:
            if r == 1024 and stage == 0:
                stage = 1
                a1 = pow(2, PM1_E1, n)
                d = gcd(a1 - 1, n)
                if 1 < d < n:
                    return d
                if d == n:
                    stage = 2
            elif r == 8192 and stage == 1:
                stage = 2
                d = gcd(pow(a1, PM1_E2, n) - 1, n)
                if 1 < d < n:
                    return d
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(128 if r - k >= 128 else r - k):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += 128
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if g != n:
            return g
        c += 2


def sigma(n):
    fac = {}
    g = gcd(n, PRIMORIAL)
    if g > 1:
        for p in SMALL:
            if p * p > n:
                break
            if g % p == 0:
                e = 0
                while n % p == 0:
                    n //= p
                    e += 1
                fac[p] = e
                if n == 1:
                    break
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        r = isqrt(m)
        if r * r == m:
            stack.append(r)
            stack.append(r)
            continue
        if is_prime(m):
            fac[m] = fac.get(m, 0) + 1
            continue
        # A few Fermat steps catch products of very close primes, and a
        # cube-root probe catches prime cubes, both far cheaper than rho.
        a = r + 1
        b2 = a * a - m
        d = 0
        for _ in range(8):
            b = isqrt(b2)
            if b * b == b2:
                d = a - b
                break
            b2 += 2 * a + 1
            a += 1
        if not d:
            t = round(m ** (1 / 3))
            if t * t * t == m:
                stack.append(t)
                stack.append(t)
                stack.append(t)
                continue
            d = pollard(m)
        stack.append(d)
        stack.append(m // d)
    out = 1
    for p, e in fac.items():
        out *= p + 1 if e == 1 else (p ** (e + 1) - 1) // (p - 1)
    return out


def main():
    idir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    odir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = [f for f in os.listdir(idir) if f.endswith(".in")][0]
    with open(os.path.join(idir, name), "rb") as fh:
        nums = list(map(int, fh.read().split()))
    cache = {}
    lines = []
    for x in nums[1:1 + nums[0]]:
        v = cache.get(x)
        if v is None:
            v = cache[x] = sigma(x)
        lines.append(str(v))
    os.makedirs(odir, exist_ok=True)
    with open(os.path.join(odir, name[:-3] + ".out"), "w") as fh:
        fh.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
