"""Cycles of the arithmetic derivative that use exactly four primes (ROADMAP Bridge B, |S| = 4).

For a set S of four primes, a cycle with prime support S has every element S-smooth, with
exponents below each prime and support a proper subset of S (proofs.md Theorem 8.1, (C1)-(C3)).
For each proper support A we enumerate B = sum_{p in A} e_p * rad/p over (S \\ A)-smooth numbers and
recover the exponents by CRT (proofs.md Lemma 1.3). States whose successor has full support are
dropped, because the step after that leaves S.

Run: python3 four_prime_sets.py 100 300
"""
import itertools
import sys
import time
from fractions import Fraction


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n + 1) if s[i]]


def smooth_upto(U, B):
    out = [1]
    for p in U:
        new = []
        for t in out:
            v, x = 0, t
            while v < p and x <= B:
                new.append(x)
                x *= p
                v += 1
        out = new
    return out


def edges4(S):
    """Map state -> successor for all in-class steps; a state is a sorted tuple of (prime, exp)."""
    f = {}
    for r in (1, 2, 3):
        for A in itertools.combinations(S, r):
            U = [p for p in S if p not in A]
            R = 1
            for p in A:
                R *= p
            bound = sum((p - 1) * (R // p) for p in A)
            Rp = [R // p for p in A]
            inv = [pow(x % p, -1, p) for x, p in zip(Rp, A)]
            for T in smooth_upto(U, bound):
                if T < 2:
                    continue
                es = []
                for k, p in enumerate(A):
                    e = (T % p) * inv[k] % p
                    if e == 0:
                        break
                    es.append(e)
                else:
                    if sum(e * x for e, x in zip(es, Rp)) != T:
                        continue
                    tgt = {p: e - 1 for p, e in zip(A, es) if e > 1}
                    x = T
                    for p in U:
                        v = 0
                        while x % p == 0:
                            x //= p
                            v += 1
                        if v:
                            tgt[p] = v
                    if len(tgt) <= 3:
                        f[tuple(sorted(zip(A, es)))] = tuple(sorted(tgt.items()))
    return f


def L(state):
    return sum(Fraction(e, p) for p, e in state)


def scan(Y):
    t = time.time()
    P = primes_upto(Y)
    sets = cycles = up_with_both = 0
    longest = 0
    for S in itertools.combinations(P, 4):
        sets += 1
        f = edges4(S)
        for a, b in f.items():
            if b in f and L(b) > 1:
                up_with_both += 1
        for x in f:
            seen = set()
            n = 0
            while x in f:
                if x in seen:
                    cycles += 1
                    print("CYCLE", S, x, flush=True)
                    break
                seen.add(x)
                x = f[x]
                n += 1
            longest = max(longest, n)
    print(f"Y={Y}: 4-sets {sets}, cycles {cycles}, L>1 states with in-set predecessor and successor "
          f"{up_with_both}, longest in-set orbit {longest}, {time.time()-t:.0f}s", flush=True)


if __name__ == "__main__":
    for Y in map(int, sys.argv[1:] or ["100"]):
        scan(Y)
