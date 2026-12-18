"""Exact rational verification of every arithmetic step in Theorem 7.7 (|S| = 4 has no nontrivial cycles).

Run: python3 verify_S4_proof.py
"""
from fractions import Fraction
import math


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def main():
    # Step 2: c4 <= 3, p3 >= 11 => c3 <= 5, p2 >= 13 => c2 <= 6 => contradiction
    assert 7 > 3
    assert 9 < 11
    assert 144 < 13**2
    assert Fraction(6, 13) + Fraction(5, 17) + Fraction(3, 19) == Fraction(3836, 4199) < 1

    # Case A: p1 = 2
    assert Fraction(5, 13) + Fraction(3, 17) < Fraction(1, 2) + Fraction(1, 11)
    assert 3 * 2 * 7 * 11 == 462 and 3 * 2 * 7 * 462 == 19404 < 11**5
    assert Fraction(4, 11) + Fraction(3, 13) < Fraction(1, 2) + Fraction(1, 7)

    # (2, 3, 7)
    assert max(3 * 7 + 2 * 2 * 7 + 6 * 2 * 3, 3 * 7 + 2 * 7 + 6 * 2 * 3, 3 * 7 + 2 * 2 * 7 + 2 * 3) == 85
    assert 11**2 > 85 and 7 * 85 + 6 == 601 < 7**4
    assert Fraction(1, 2) + Fraction(2, 3) + Fraction(3, 7) + Fraction(1, 11) < 2

    # (2, 5, 7)
    assert max(5 * 7 + 4 * 2 * 7 + 6 * 2 * 5, 5 * 7 + 2 * 7 + 6 * 2 * 5, 5 * 7 + 4 * 2 * 7 + 2 * 5) == 151
    assert 11**3 > 151 and 13 * 151 + 20 == 1983 < 7**4
    assert Fraction(1, 2) + Fraction(4, 5) + Fraction(3, 7) + Fraction(2, 11) < 2

    # (2, 3, 5)
    assert max(3 * 5 + 2 * 2 * 5 + 4 * 2 * 3, 3 * 5 + 2 * 5 + 4 * 2 * 3, 3 * 5 + 2 * 2 * 5 + 2 * 3) == 59
    assert 7**3 > 59 and 7 * 59 + 12 == 425 < 5**4
    assert 11**2 > 59 and Fraction(1, 2) + Fraction(2, 3) + Fraction(3, 5) + Fraction(1, 11) < 2
    assert 7 * 7 + 12 == 61 < 5**3 and Fraction(1, 2) + Fraction(2, 3) + Fraction(2, 5) + Fraction(2, 7) < 2

    # Case B: p1 >= 3, p2 = 11
    # (3, 11)
    assert Fraction(8) / (Fraction(1, 3) + Fraction(1, 11)) < 19
    assert 7 * 11 * 17 == 1309 < 19**3
    assert Fraction(5, 17) + Fraction(2, 19) < Fraction(1, 3) + Fraction(1, 11)
    assert 7 * 11 * 13 == 1001 < 17**3 and 7 * 13 * 1001 == 91091 < 11**5
    assert Fraction(2, 3) + Fraction(4, 11) + Fraction(5, 13) + Fraction(2, 17) < 2

    # (5, 11)
    assert Fraction(8) / (Fraction(1, 5) + Fraction(1, 11)) < 29
    assert 11 * 11 * 23 == 2783 < 17**3 and 11 * 23 * 2783 == 704099 < 11**6
    assert Fraction(4, 5) + Fraction(5, 11) + Fraction(5, 13) + Fraction(2, 17) < 2

    # (7, 11)
    assert Fraction(8) / (Fraction(1, 7) + Fraction(1, 11)) < 37
    assert 15 * 11 * 31 == 5115 < 19**3 and 15 * 11 * 13 == 2145 < 17**3
    assert 15 * 31 * 5115 == 2378475 < 11**7
    assert Fraction(6, 7) + Fraction(6, 11) + Fraction(5, 13) + Fraction(2, 17) < 2

    # Case C: p1 >= 3, p2 <= 7
    # C1: (3, 7)
    assert Fraction(8) / (Fraction(1, 3) + Fraction(1, 7)) < 17
    assert 7 * 7 * 13 == 637 < 17**3 and 7 * 7 * 637 == 31213 < 13**5
    assert Fraction(4, 13) + Fraction(2, 17) < Fraction(1, 3) + Fraction(1, 7)
    assert 7 * 7 * 11 == 539 < 13**3 and 7 * 7 * 539 == 26411 < 11**5
    assert 29**2 > 539 and Fraction(4, 11) + Fraction(1, 29) < Fraction(1, 3) + Fraction(1, 7)
    assert 7 * 7 * 23 == 1127 < 11**3 and Fraction(2, 11) + Fraction(2, 13) < Fraction(1, 3) + Fraction(1, 7)

    # C2: (5, 7)
    assert Fraction(8) / (Fraction(1, 5) + Fraction(1, 7)) < 29
    assert 11 * 7 * 23 == 1771 < 19**3 and 11 * 7 * 1771 == 136367 < 17**5
    assert Fraction(4, 17) + Fraction(2, 19) < Fraction(1, 5) + Fraction(1, 7)
    assert 11 * 7 * 13 == 1001 < 17**3 and 11 * 7 * 1001 == 77077 < 13**5
    assert 37**2 > 1001 and Fraction(4, 13) + Fraction(1, 37) < Fraction(1, 5) + Fraction(1, 7)
    assert 11 * 7 * 31 == 2387 < 13**4 and Fraction(3, 13) + Fraction(2, 19) < Fraction(1, 5) + Fraction(1, 7)
    assert 11 * 7 * 17 == 1309 < 13**3 and Fraction(2, 13) + Fraction(2, 17) < Fraction(1, 5) + Fraction(1, 7)
    # (5, 7, 11)
    assert 11 * 7 * 11 == 847 < 13**3 and 11 * 7 * 847 == 65219 < 11**5
    assert max(7 * 11 + 6 * 5 * 11 + 4 * 5 * 7, 4 * 7 * 11 + 5 * 11 + 4 * 5 * 7, 4 * 7 * 11 + 6 * 5 * 11 + 5 * 7) == 673
    assert 29**2 > 673 and 64 * 673 + 55 == 43127 < 7**6
    assert Fraction(4, 5) + Fraction(5, 7) + Fraction(4, 11) + Fraction(1, 29) < 2
    assert max(31 * 23 + 110, 49 * 23 + 110, 64 * 23 + 55) == 1527 < 7**4
    assert Fraction(4, 5) + Fraction(3, 7) + Fraction(4, 11) + Fraction(2, 13) < 2

    # C3: (3, 5)
    assert Fraction(8) / (Fraction(1, 3) + Fraction(1, 5)) == 15
    assert 7 * 5 * 13 == 455 < 17**3 and Fraction(5, 13) + Fraction(2, 17) < Fraction(1, 3) + Fraction(1, 5)
    assert 7 * 5 * 11 == 385 < 13**3 and 7 * 5 * 385 == 13475 < 11**4
    assert Fraction(3, 11) + Fraction(2, 13) < Fraction(1, 3) + Fraction(1, 5)
    # (3, 5, 7)
    assert max(5 * 7 + 4 * 3 * 7 + 6 * 3 * 5, 2 * 5 * 7 + 3 * 7 + 6 * 3 * 5, 2 * 5 * 7 + 4 * 3 * 7 + 3 * 5) == 209
    assert 11**3 > 209 and 17**2 > 209
    assert max(17 * 13 + 30, 13 * 13 + 30, 22 * 13 + 15) == 301 < 7**3
    assert Fraction(2, 3) + Fraction(4, 5) + Fraction(2, 7) + Fraction(2, 11) < 2
    assert 22 * 209 + 15 == 4613 < 2 * 7**4
    assert Fraction(2, 3) + Fraction(4, 5) + Fraction(3, 7) + Fraction(1, 17) < 2
    assert 4 * 209 + 5 == 841 < 7**4
    assert 7**4 - 15 == 2386 == 2 * 1193 and is_prime(1193)

    print("[PASS] All arithmetic steps in the pure pen-and-paper proof of Theorem 7.7 (|S| = 4) verified exactly!")


if __name__ == "__main__":
    main()
