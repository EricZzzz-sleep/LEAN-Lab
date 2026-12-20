"""A088643 endgame exhaustive check (2026-12-19).

State at frontier a: cur and the hole set H ⊂ (a, a+D]; unused = {1..a-1} ∪ H.
The future of the greedy depends only on this state. We enumerate every
parity-feasible state (cur = a, or cur a used number in the window) and check
the greedy uses up every unused number.

Result reported in notes/computations.md: a = 30..37, D = 17 -> 0 failures.
Usage: python3 endgame_check.py [D]   (D=17 takes ~1 min in CPython)
"""
import sys

M = 400
isp = [True] * (M + 1); isp[0] = isp[1] = False
for i in range(2, int(M ** .5) + 1):
    if isp[i]:
        for j in range(i * i, M + 1, i): isp[j] = False

def finishes(cur, U):
    U = set(U)
    while U:
        nxt = next((y for y in sorted(U, reverse=True) if isp[cur + y]), None)
        if nxt is None: return False
        U.remove(nxt); cur = nxt
    return True

def endgame_check(a, D):
    tot = fail = 0
    win = list(range(a + 1, a + D + 1)); base = list(range(1, a))
    bE = sum(1 for u in base if u % 2 == 0); bO = len(base) - bE
    for mask in range(1 << D):
        H = [win[i] for i in range(D) if mask >> i & 1]
        e = sum(1 for h in H if h % 2 == 0); E = bE + e; O = bO + len(H) - e
        for cur in [a] + [w for w in win if w not in H]:
            nP = O if cur % 2 == 0 else E; nQ = E + O - nP
            if not (nP == nQ or nP == nQ + 1): continue   # alternating parity
            tot += 1
            if not finishes(cur, base + H): fail += 1
    return tot, fail

if __name__ == "__main__":
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 17
    for a in range(30, 38):
        print(a, D, *endgame_check(a, D))
