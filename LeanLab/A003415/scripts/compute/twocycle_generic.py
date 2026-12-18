"""Generic exhaustive solver: all disjoint prime sets P (|P|=k), Q (|Q|=l) with
   (sum_{p in P} 1/p) * (sum_{q in Q} 1/q) = T  (T = Tn/Td).  No use of the T=1 product identity.
Used (i) to validate the search logic against brute force for T != 1, (ii) as an independent check at T=1."""
import sys, math, time
from fractions import Fraction as Fr
from sympy import isprime, nextprime, divisors, primerange
import bisect
SMALL = list(primerange(2, 2_000_000))
def primes_from(t):
    i = bisect.bisect_left(SMALL, t)
    for p in SMALL[i:]: yield p
    p = max(t-1, SMALL[-1])
    while True:
        p = nextprime(p); yield p
class G:
    def __init__(s, k, l, T): s.k, s.l, s.T = k, l, Fr(T); s.sols = set(); s.nodes = 0
    def run(s): s.dfs((), (), Fr(0), Fr(0), 2); return s.sols
    def add(s, P, Q):
        P, Q = tuple(sorted(P)), tuple(sorted(Q))
        assert len(set(P)|set(Q)) == len(P)+len(Q)
        assert sum(Fr(1,p) for p in P)*sum(Fr(1,q) for q in Q) == s.T
        s.sols.add((P, Q))
    def egypt(s, r, cnt, t, used):
        """all sets of cnt distinct primes >= t, not in used, with sum 1/q = r"""
        s.nodes += 1
        if r <= 0: return
        if cnt == 1:
            if r.numerator == 1 and r.denominator >= t and r.denominator not in used and isprime(r.denominator):
                yield (r.denominator,)
            return
        if cnt == 2:
            a, b = r.numerator, r.denominator  # (a q1 - b)(a q2 - b) = b^2
            for u in divisors(b*b):
                if (u + b) % a: continue
                v = b*b//u
                if (v + b) % a: continue
                q1, q2 = (u+b)//a, (v+b)//a
                if t <= q1 < q2 and q1 not in used and q2 not in used and isprime(q1) and isprime(q2):
                    yield (q1, q2)
            return
        for q in primes_from(t):
            if Fr(cnt, q) < r: break
            if q in used: continue
            for rest in s.egypt(r - Fr(1, q), cnt-1, q+1, used): yield (q,)+rest
    def dfs(s, P, Q, SP, SQ, t):
        s.nodes += 1
        kr, lr = s.k-len(P), s.l-len(Q); used = set(P)|set(Q)
        if kr == 0:
            if SP == 0: return
            for rest in s.egypt(s.T/SP - SQ, lr, t, used): s.add(P, Q+rest)
            return
        if lr == 0:
            if SQ == 0: return
            for rest in s.egypt(s.T/SQ - SP, kr, t, used): s.add(P+rest, Q)
            return
        if SP*SQ >= s.T: return
        if kr == 1 and lr == 1:
            # Td(ap+b)(cq+d) = Tn bd pq  ->  (Mp - Td bc)(Mq - Td ad) = Tn Td (bd)^2
            a, b, c, d = SP.numerator, SP.denominator, SQ.numerator, SQ.denominator
            Tn, Td = s.T.numerator, s.T.denominator
            M = Tn*b*d - Td*a*c
            NN = Tn*Td*(b*d)**2
            for u in divisors(NN):
                if (u + Td*b*c) % M: continue
                v = NN//u
                if (v + Td*a*d) % M: continue
                p, q = (u + Td*b*c)//M, (v + Td*a*d)//M
                if p >= t and q >= t and p != q and isprime(p) and isprime(q):
                    s.add(P+(p,), Q+(q,))
            return
        for p in primes_from(t):
            if (SP + Fr(kr, p))*(SQ + Fr(lr, p)) < s.T: break
            s.dfs(P+(p,), Q, SP+Fr(1,p), SQ, p+1)
            s.dfs(P, Q+(p,), SP, SQ+Fr(1,p), p+1)
if __name__ == "__main__":
    k, l = int(sys.argv[1]), int(sys.argv[2]); T = Fr(sys.argv[3]) if len(sys.argv) > 3 else Fr(1)
    t0 = time.time(); g = G(k, l, T); sols = g.run()
    print(f"generic k={k} l={l} T={T} sols={len(sols)} nodes={g.nodes} time={time.time()-t0:.1f}s")
    for x in sorted(sols)[:20]: print("  ", x)
