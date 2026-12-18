"""Exhaustive search for 2-cycles of the arithmetic derivative with |P|=k, |Q|=l.
2-cycle n<->m (n!=m) <=> n=prod P, m=prod Q squarefree, P,Q disjoint primes, and
   e_{k-1}(P) = prod Q  and  e_{l-1}(Q) = prod P      (equivalently (sum 1/p)(sum 1/q) = 1).
DFS over primes in increasing order, each assigned to P, Q or skipped.
Exact rational arithmetic; complete when one side has its full count (then the other side is forced:
its product is known)."""
import sys, math, time, bisect
from sympy import isprime, nextprime, primerange
SMALL = list(primerange(2, 2_000_000))
def primes_from(t):
    i = bisect.bisect_left(SMALL, t)
    while i < len(SMALL):
        yield SMALL[i]; i += 1
    p = max(t-1, SMALL[-1])
    while True:
        p = nextprime(p); yield p

class Search:
    def __init__(self, k, l, loopcap=10**7):
        self.k, self.l = k, l; self.sols = []; self.nodes = 0; self.loopcap = loopcap; self.capped = []
    def run(self):
        self.dfs((), (), 0, 1, 0, 1, 2)
        return self.sols
    def check_full(self, P, Q):
        bP = math.prod(P); aP = sum(bP//p for p in P)
        bQ = math.prod(Q); aQ = sum(bQ//q for q in Q)
        if aP == bQ and aQ == bP and set(P).isdisjoint(Q):
            self.sols.append((P, Q)); print("SOLUTION", P, Q, flush=True)
    def complete(self, F, Fn, Fd, G, kr, t, swap):
        gp = math.prod(G)
        if Fn % gp: return
        R = Fn // gp
        if math.gcd(R, gp) != 1: return
        gn = sum(gp//q for q in G)
        rn = Fd*gp - gn*Fn; rd = Fn*gp
        if rn <= 0: return
        self._finish(F, G, R, rn, rd, kr, t, swap)
    def _finish(self, F, G, R, rn, rd, kr, t, swap):
        self.nodes += 1
        if kr == 1:
            if R >= t and rn*R == rd and isprime(R):
                P, Q = (F, G+(R,)) if not swap else (G+(R,), F); self.check_full(P, Q)
            return
        if kr == 2:
            if (rn*R) % rd: return
            s = rn*R//rd; disc = s*s - 4*R
            if disc < 0: return
            sq = math.isqrt(disc)
            if sq*sq != disc or (s+sq) % 2: return
            q1, q2 = (s-sq)//2, (s+sq)//2
            if q1 >= t and q1 < q2 and isprime(q1) and isprime(q2):
                P, Q = (F, G+(q1, q2)) if not swap else (G+(q1, q2), F); self.check_full(P, Q)
            return
        hi = min(kr*rd//rn, math.isqrt(R))
        n = 0
        for q in primes_from(t):
            if q > hi: break
            n += 1
            if n > self.loopcap: self.capped.append(('finish', F, G, kr)); return
            if R % q == 0:
                nrn = rn*q - rd; nrd = rd*q
                if nrn > 0: self._finish(F, G+(q,), R//q, nrn, nrd, kr-1, q+1, swap)
    def dfs(self, P, Q, an, ad, bn, bd, t):
        k, l = self.k, self.l; kr = k-len(P); lr = l-len(Q)
        self.nodes += 1
        if kr == 0: return self.complete(P, an, ad, Q, lr, t, False)
        if lr == 0: return self.complete(Q, bn, bd, P, kr, t, True)
        if an*bn >= ad*bd: return
        if kr == 1 and lr == 1:
            a, b, c, d = an, ad, bn, bd
            M = b*d - a*c; N = b*d
            divs = [1]
            for p in list(P)+list(Q): divs = [x*y for x in divs for y in (1, p, p*p)]
            for u in divs:
                if (u + b*c) % M: continue
                p = (u + b*c)//M; v = N*N//u
                if (v + a*d) % M: continue
                q = (v + a*d)//M
                if p >= t and q >= t and p != q and isprime(p) and isprime(q):
                    self.check_full(P+(p,), Q+(q,))
            return
        n = 0
        for p in primes_from(t):
            if (an*p + kr*ad)*(bn*p + lr*bd) < ad*bd*p*p: break
            n += 1
            if n > self.loopcap: self.capped.append(('dfs', P, Q)); return
            self.dfs(P+(p,), Q, an*p+ad, ad*p, bn, bd, p+1)
            self.dfs(P, Q+(p,), an, ad, bn*p+bd, bd*p, p+1)

if __name__ == "__main__":
    k, l = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time(); S = Search(k, l); sols = S.run()
    print(f"k={k} l={l} sols={len(sols)} nodes={S.nodes} capped={len(S.capped)} time={time.time()-t0:.1f}s", flush=True)

def run_kl(kl):
    k, l = kl; t = time.time(); S = Search(k, l); S.run()
    return (k, l, [list(map(list, x)) for x in S.sols], S.nodes, len(S.capped), time.time()-t)
