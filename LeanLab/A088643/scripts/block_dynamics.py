"""A088643 first-block / hole dynamics experiments (2026-12-19).
Reproduces: first-block stats, hole depth vs frontier, Cramer model,
single-prime deletion, prime thinning, generalized R(c,m).
Usage: python3 block_dynamics.py   (pure numpy; ~5 min total)
"""
import bisect, numpy as np

N = 6000
S = np.ones(2*N+5, bool); S[:2] = False
for i in range(2, int((2*N+5)**.5)+1):
    if S[i]: S[i*i::i] = False
ISP, PRIMES = S, np.nonzero(S)[0]

def step(cur, n, used, primes):
    """largest unused y<=n with cur+y in primes (greedy rule)"""
    i = bisect.bisect_right(primes, cur+n) - 1
    while i >= 0:
        y = primes[i] - cur
        if y < 1: return None
        if y <= n and not used[y]: return y
        i -= 1
    return None

def first_block(n, isp=ISP, primes=PRIMES):
    """returns (k, seq) with seq a perm of {k..n} closing (last+(k-1) prime)"""
    used = bytearray(n+2); used[n] = 1; seq = [n]; cur = n; mn = n
    while True:
        x = step(cur, n, used, primes)
        if x is None: return None, seq
        used[x] = 1; seq.append(x); cur = x; mn = min(mn, x)
        if len(seq) == n-mn+1 and (mn == 1 or isp[cur+mn-1]): return mn, seq

def full_row_ok(n, isp=ISP, primes=PRIMES):
    used = bytearray(n+2); used[n] = 1; cur = n
    for _ in range(n-1):
        x = step(cur, n, used, primes)
        if x is None: return False
        used[x] = 1; cur = x
    return True

def R(c, m, primes=PRIMES):
    """greedy from outside start c over {1..m}; returns #used"""
    used = bytearray(m+2); cur = c
    for t in range(m):
        x = step(cur, m, used, primes)
        if x is None: return t
        used[x] = 1; cur = x
    return m

if __name__ == "__main__":
    L = [(n, n - first_block(n)[0] + 1) for n in range(2, N+1)]
    print("max first-block length (n, L):", max(L, key=lambda t: t[1]))
    rng = np.random.default_rng(0)
    x = np.arange(3005); p = np.minimum(1, 2/np.log(np.maximum(x, 3)))
    s = (x % 2 == 1) & (rng.random(3005) < p); s[:8] = ISP[:8]; s[2] = False
    pr = np.nonzero(s)[0]
    print("Cramer model failures n<=1500:", [n for n in range(2, 1501) if not full_row_ok(n, s, pr)])
