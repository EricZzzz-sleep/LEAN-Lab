# brute force vs generic DFS for several T != 1, primes < B
import itertools, random
from fractions import Fraction as Fr
from sympy import primerange
from twocycle_generic import G
B = 50; PR = list(primerange(2, B)); random.seed(1)
def S(X): return sum(Fr(1,x) for x in X)
tests = []
for (k, l) in [(1,1),(1,2),(2,2),(2,3),(1,3),(3,3)]:
    # pick T values realized by random small sets, plus a few fixed
    Ts = set()
    for _ in range(3):
        X = random.sample(PR, k+l); Ts.add(S(X[:k])*S(X[k:]))
    for T in Ts: tests.append((k, l, T))
bad = 0
for k, l, T in tests:
    brute = set()
    for P in itertools.combinations(PR, k):
        sp = S(P)
        for Q in itertools.combinations([p for p in PR if p not in P], l):
            if sp*S(Q) == T: brute.add((P, Q))
    g = G(k, l, T); sols = g.run()
    small = {x for x in sols if max(x[0]+x[1]) < B}
    ok = small == brute
    bad += not ok
    print(k, l, T, "brute", len(brute), "dfs(all)", len(sols), "dfs(<B)", len(small), "OK" if ok else "MISMATCH")
print("mismatches:", bad)
