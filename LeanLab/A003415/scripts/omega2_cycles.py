"""Search for cycles all of whose elements have at most two distinct prime
factors, using only primes <= Y (proofs.md Proposition 7.1).

States: type I  x^a with a = w^i < x;  type II  x^alpha * y.
Run: python3 omega2_cycles.py 1000
"""
import sys
import time


def run(Y):
    t = time.time()
    N = 2 * Y * Y + 10
    spf = [0] * N
    for i in range(2, int(N**0.5) + 1):
        if spf[i] == 0:
            for j in range(i * i, N, i):
                if spf[j] == 0:
                    spf[j] = i

    def fac(n):
        d = {}
        while n > 1:
            p = spf[n] or n
            d[p] = d.get(p, 0) + 1
            n //= p
        return d

    primes = [p for p in range(2, Y + 1) if spf[p] == 0]

    def key(d):
        return tuple(sorted(d.items()))

    def ok(d):
        return len(d) <= 2 and all(e < p and p <= Y for p, e in d.items())

    f = {}
    for x in primes:  # type I
        for a in range(2, x):
            d = fac(a)
            if len(d) != 1:
                continue
            tgt = {x: a - 1, **d}
            if ok(tgt):
                f[((x, a),)] = key(tgt)
    for x in primes:  # type II
        for y in primes:
            if y == x:
                continue
            for al in range(1, x):
                d = fac(al * y + x)
                if len(d) + (al > 1) > 2:
                    continue
                if al > 1:
                    d[x] = al - 1
                if ok(d):
                    f[key({x: al, y: 1})] = key(d)
    color, cyc = {}, []
    for x0 in f:
        path, x = [], x0
        while x in f and x not in color:
            color[x] = x0
            path.append(x)
            x = f[x]
        if x in f and color.get(x) == x0:
            cyc.append(path[path.index(x) :])
    print(f"Y={Y}: states with an in-class edge {len(f)}, cycles {cyc}, {time.time()-t:.0f}s")


if __name__ == "__main__":
    for Y in map(int, sys.argv[1:] or ["200"]):
        run(Y)
