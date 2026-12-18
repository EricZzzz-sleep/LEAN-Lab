"""Search for cycles of the arithmetic derivative among X-smooth numbers.

By proofs.md Theorem 6.2 every element of a nontrivial cycle lies in the box
B_S = {prod_{p in S} p^e_p : 0 <= e_p < p}. An edge s -> s' inside the box is
determined by the support A of s and T = sum_{p in A} e_p * R/p (R = prod A):
T must be (S \\ A)-smooth with exponents below each prime, and e_p is fixed by
e_p = T * (R/p)^{-1} mod p (Lemma 1.3). So we enumerate T instead of the box.

Run: python3 smooth_box_crt.py 23 29 37
"""
import sys
import time


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n + 1) if s[i]]


def smooth_upto(U, B):
    """All prod p^v (p in U, 0 <= v < p) that are <= B."""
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


def box_edges(S):
    r = len(S)
    W = [1] * r  # mixed-radix code of an exponent vector
    for i in range(1, r):
        W[i] = W[i - 1] * S[i - 1]
    f = {}
    for mask in range(1, 1 << r):
        Ai = [i for i in range(r) if mask >> i & 1]
        Ui = [i for i in range(r) if not mask >> i & 1]
        A = [S[i] for i in Ai]
        R = 1
        for p in A:
            R *= p
        B = sum((p - 1) * (R // p) for p in A)
        Rp = [R // p for p in A]
        inv = [pow(rp % p, -1, p) for rp, p in zip(Rp, A)]
        for T in smooth_upto([S[i] for i in Ui], B):
            src = tgt = tot = 0
            good = True
            for k, i in enumerate(Ai):
                p = A[k]
                e = (T % p) * inv[k] % p
                if e == 0:
                    good = False
                    break
                tot += e * Rp[k]
                src += e * W[i]
                tgt += (e - 1) * W[i]
            if not good or tot != T:
                continue
            x = T
            for i in Ui:
                p, v = S[i], 0
                while x % p == 0:
                    x //= p
                    v += 1
                tgt += v * W[i]
            f[src] = tgt
    return f


def find_cycles(f):
    color, cycles = {}, []
    for x0 in f:
        path, x = [], x0
        while x in f and x not in color:
            color[x] = x0
            path.append(x)
            x = f[x]
        if x in f and color.get(x) == x0:
            cycles.append(path[path.index(x) :])
    return cycles


if __name__ == "__main__":
    for X in map(int, sys.argv[1:] or ["23"]):
        t = time.time()
        S = [p for p in primes_upto(X)]
        f = box_edges(S)
        cyc = find_cycles(f)
        longest = 0
        for x in f:
            n = 0
            while x in f:
                x = f[x]
                n += 1
            longest = max(longest, n)
        print(f"X={X}: in-box edges {len(f)}, cycles {len(cyc)}, longest in-box orbit {longest}, {time.time()-t:.1f}s", flush=True)
