<!-- Status summary added on push, 2026-12-22 -->
> **Status, read this first.**
> - **This is not an unconditional proof.** The main theorem is **conditional on the weak Cramér conjecture** (prime gaps G(x) ≪ (log x)^C).
> - **Proved rigorously:** Lemmas 1–5 (missing-pair lemma, translate lemma, record lemma, record/prime-gap lemma, pair inequality).
> - **Not checked:** the exceptional-set inputs (Lavrik / Perelli–Pintz type, including the needed range and constants) have **not** been checked line by line.
> - **Open:**
>   - condition (D), the depth bound at record steps;
>   - a quantitative, unconditional Pintz-type exceptional set for prime differences.
>
> Pintz's Theorem 17 (JTNB 2009) is stated in a survey without proof, size ranges or representation counts.

# A055265: conditional proof that it is a permutation

**Sequence.** a(1)=1. For n ≥ 2, a(n) is the smallest positive integer not used before such that a(n−1)+a(n) is prime.

**Basic facts.**
- The sequence is infinite: by Dirichlet, a next term always exists (Sloane).
- Every prime sum is odd. The only even prime, 2 = 1+1, would need 1 twice, which is impossible. So the parity of the terms alternates.
- The terms are distinct, so a(n) → ∞.

## Lemma 1 (missing numbers come in pairs)

If some positive integer never appears, then both the smallest missing odd number m_o and the smallest missing even number m_e exist.

*Proof.* Let m be the smallest missing number. Assume m is odd; the even case is symmetric. Suppose, for contradiction, that every even number appears. Let N0 be a time after which every number below m has appeared.

Take a prime p large enough that the even number p−m has not appeared by time N0. By assumption it appears at some time t > N0. The term a(t+1) must be odd, because parities alternate. At time t, the smallest unused odd number is m, since every number below m is used. Also (p−m)+m = p is prime. So a(t+1) = m, which contradicts m never appearing. ∎

## Lemma 2 (translate lemma)

Let N1 be a time after which every odd number below m_o and every even number below m_e has appeared.

**(a) Permanently missing numbers.** If an even number x appears after N1, then x + m_o is composite. Otherwise the next term would be m_o, the smallest unused odd number. Consequently, for every prime p > P0 (a constant), the even number p − m_o never appears. The odd case is symmetric: x + m_e is composite, and p − m_e never appears.

**(b) The translate condition.** Let w = a(t) be odd with t > N1, and let z = a(t+1). Then for every prime p with P0 < p < m_o + z, the number (w − m_o) + p is composite.

*Proof of (b).* For such p, the number y = p − m_o is even, unused (by (a)), and smaller than z. If w + y were prime, then y would be a valid candidate smaller than z, which contradicts the choice of z. Note that w + y = (w − m_o) + p. The case of an even w is symmetric, using m_e. ∎

## Lemma 3 (records)

Let R be the current maximum, and suppose the next step w → z sets a new record z > R. Every number above R is unused at that moment. So z = q − w, where q is the least prime above w + R. Hence z − R ≤ G(2R) + 1, where G(x) is the largest prime gap below x.

Consequently, the number of record steps whose record value lies in [X/2, X] is at least X/(2G(2X)+2). Their starting values w are pairwise distinct.

## Analytic input (L)

This is the exceptional-set theorem for prime pairs with a given difference (Lavrik 1961; Wolke; Perelli–Pintz 1992). For every B > 0, all but O(N (log N)^{−B}) even numbers d ≤ N satisfy

#{p ≤ N : p + d prime} ≍ 𝔖(d) N / log² N.

Here 𝔖(d) ≥ 1 for even d.

**Range d ≤ N (sketch, standard).** For d ≤ N, write
R(d) = Σ_{n≤N} Λ(n)Λ(n+d) = ∫₀¹ S_N(α) · conj(S_{2N}(α)) · e(dα) dα,
where S_M(α) = Σ_{m≤M} Λ(m) e(mα). The integral picks out the pairs with m = n+d. Since m ≤ 2N, this pairing holds for every d ≤ N.

- *Minor arcs.* By Bessel's inequality, Σ_d |∫_minor|² ≤ sup_minor |S_N|² · ∫|S_{2N}|². Vinogradov's estimate gives sup_minor |S_N| ≪ N L^{−A}, and Parseval gives ∫|S_{2N}|² ≪ N L. Together this is ≪ N³ L^{−2A+1}.
- *Major arcs.* By Siegel–Walfisz, they give the main term 𝔖(d)·N + O(N L^{−A}).

Chebyshev's inequality then gives at most O(N L^{−B}) exceptional d ≤ N. This follows the same line as Lavrik (1961) and Perelli–Pintz (1992); the restriction 2k ≤ N/2 in Perelli–Pintz comes from their short-interval setting. I have not written out every constant, but the structure carries over without change.

## Theorem (conditional)

If G(x) ≪ (log x)^C for some constant C (the weak Cramér conjecture), then A055265 is a permutation of the positive integers.

*Proof.* Suppose some number is missing. Then m_o and m_e exist by Lemma 1.

By Lemma 3, the window [X/2, X] contains at least c·X/(log X)^C record steps. Their starting values are distinct. Choose the parity class that holds at least half of them; say the starts are odd, so we use m_o.

Each start w gives an even difference d = w − m_o < z ≤ X. Apply (L) with N = X/2 − 1 < m_o + z, and B = C + 1. The exceptional set is smaller than the number of starts, so some start w has a non-exceptional d. For that d there are ≫ N / log² N primes p ≤ N with p + d prime. Only finitely many of them satisfy p ≤ P0, so some prime p with P0 < p < m_o + z has (w − m_o) + p prime. This contradicts Lemma 2(b). ∎

## What is missing for an unconditional proof

Only Lemma 3 uses the weak Cramér conjecture. An unconditional proof would follow from either of these:

1. The record count is at least X/(log X)^C. This is a statement about the sequence alone. Computed data, first 10^6 terms: records up to X are 0.193X at X = 10^4, 0.152X at 10^5 and 0.134X at 5·10^5. The largest increase between consecutive records is 120.
2. A stronger short-interval exceptional set, of size below X^{0.475}, to match the unconditional bound G(x) ≤ x^{0.525} (Baker–Harman–Pintz). Known results are far from this.

## Attempt on the record count (2026-12-22)

**Exact reduction.** Let R_k be the k-th record and w_k the term just before it. Then R_{k+1} − R_k = δ(w_k + R_k), where δ(s) is the distance from s to the next prime. So the record count up to X is ≫ X/(log X)^C if and only if the points s_k = w_k + R_k avoid long prime gaps on average.

**Why known results are not enough.**
- Unconditionally we do not even know that almost every interval of length (log x)^C contains a prime. Known almost-all results need length x^{1/20} or more.
- So for points s_k produced by the sequence itself, an unconditional average bound is beyond current technique, unless some new structural property of the sequence is found.

**Under RH + GRH, the argument almost closes.**
- Under RH (Cramér), G(x) ≪ x^{1/2} log x, so the window [X/2, X] contains ≫ X^{1/2}/log X records.
- Under GRH, the Goldbach exceptional set is E(N) ≪ N^{1/2} (log N)^3 (Goldston). The analogue for differences presumably has the same order, but I have not checked it.
- The gap is a factor of (log X)^4. Even under RH and GRH, the argument still falls short.

## Studying w_k against R_k (2026-12-22, second pass)

Data from the first 10^6 terms, 126,644 record steps:
- 26% of record steps start from the previous record itself (w_k = R_k).
- R_k − w_k has median 8, 99th percentile 65 and maximum 140.
- The prime q_k = w_k + R_{k+1} is shared by several record steps. The largest multiplicity is 9; 60% of record steps share their q_k with another.

**Lemma 4 (records and prime gaps).** Every record step k maps to a prime-free interval I_k = (s_k, q_k) of length δ_k, and q_k is the prime at its right end. Let M(q) be the number of record steps whose interval ends at q. Then

Σ_{k: δ_k > h} δ_k ≤ Σ_{gaps of length G > h} G · M(right end of the gap).

**Reflection structure.** In the case w_k = R_k we have s_k = 2R_k, and the next record gives s_{k+1} ≥ 2q_k − s_k > q_k. So for those steps every prime gap is used at most once.

**Conditional unconditional route.** Suppose M(q) ≤ C, a purely combinatorial claim about the sequence that involves no further prime input. Then:
1. By the almost-all short-interval theorem (Jia 1996; Harman's book), for θ > 1/20, the gaps of length > X^θ in [X, 3X] have total length o(X). By Lemma 4, the record steps with δ_k > h = X^θ cover only o(X) of the window [X/2, X]. So the number of records in the window is ≫ X^{1−θ} ≈ X^{0.95}.
2. This must then beat the exceptional set of the prime-difference problem, E(N) ≪ N^{0.95−ε}. Power-saving bounds of this kind are known for Goldbach: Chen–Liu 0.95, Li 0.921, Lu 0.879, Pintz 0.72. Whether the same exponents hold for differences p' − p = d is **still to be checked**.

So the remaining gap is now: **(M) every prime q is the right end of at most C record intervals**, plus checking the exceptional-set exponent for differences. (M) is a statement about the structure of the sequence; it is not a short-interval prime problem.

## Attempt on (M) and literature check (2026-12-22, third pass)

**Lemma 5 (pair inequality, proved).** Let D_k = R_k − w_k be the "depth" of record step k. If two record steps k < j end at the same prime q (q_k = q_j = q), then

δ_k + δ_j ≤ D_j.

*Proof.*
- Since j > k, we have R_j ≥ R_{k+1} = q − w_k.
- Also s_j = w_j + R_j < q, so w_j < w_k.
- Then δ_j = q − w_j − R_j ≤ w_k − w_j = (R_k − D_k) − (R_j − D_j) ≤ D_j − (R_j − R_k).
- Finally R_j − R_k ≥ R_{k+1} − R_k = δ_k. ∎

Checked by computer: 118,315 sharing pairs, 0 violations.

**Corollary.** A record step with δ_j > h that is not the first to end at its prime q has D_j > h. The first record steps ending at distinct primes have disjoint prime-free intervals. Therefore

Σ_{k: δ_k>h} δ_k ≤ Σ_{gaps G>h} G + Σ_{k: D_k>h, δ_k>h} δ_k.

So (M) can be replaced by the weaker condition **(D): Σ_{k: D_k > h, δ_k > h} δ_k = o(X)**. This holds in particular if D_k ≤ h for all large k.

**Literature.** Li–Liu (arXiv 2610.26756) cite Pintz [Theorem 17]: the exceptional set for differences satisfies **E_−(N) ≪ N^{ϑ} with ϑ < 2/3, unconditionally**. They also state that the methods for sums carry over to differences. Caveat: their E_− places no size restriction on the primes, while we need p ≤ N. A circle-method proof normally produces such representations, but I have not checked this against Pintz's original.

**Effect on the parameters.** We need records ≫ X^{1−θ} > X^{2/3}, so θ < 1/3. Almost all intervals of length x^θ contain primes for θ > 1/20, so any θ ∈ (1/20, 1/3) works. **(D) is therefore needed only with h = X^{1/3−ε}.**

**Data for D (first 2·10^6 terms):**

| R range | max D_k | max δ_k |
|---|---|---|
| 10^3 to 10^4 | 63 | 41 |
| 10^4 to 10^5 | 97 | 79 |
| 10^5 to 10^6 | 140 | 120 |
| 10^6 to 2·10^6 | 150 | 143 |

So max D ≈ max δ + 20, growing like 0.7(log R)^2. This is far below X^{1/3}.

**Status.** Unconditional theorem ⇐ (D) with h = X^{1/3−ε}, plus Pintz's difference bound with the p ≤ N range checked. (D) is not proved. It is a depth bound like the hole depth in A088643, but it needs only a power bound X^{1/3}, not a polylog one. Even "D_k ≤ local prime gap" would not be enough unconditionally, since the known gap bound is x^{0.525}.

## (D) attempt and Pintz check (2026-12-22, fourth pass)

**The exact form of the analytic input that is needed (correcting the earlier wording).** For a record step k, set Y = q_k = w_k + z_k and d = w_k − m. We need a prime pair p' − p = d with p' < Y. Then p = p' − d < z + m, as Lemma 2(b) requires.
- Since w < z, we have d < Y/2.
- To handle a batch of records with q_k ∈ [Y0, 2Y0], use the scale Y0. A pair with p' ≤ Y0 ≤ q_k is then valid for every record in the batch.
- We need **many** representations, not just one, so that some p avoids the finite set p ≤ P0.

So the required statement is: *for all even d ≤ Y/2 outside a set of size ≪ Y^ϑ, Σ_{p'≤Y, p'−p=d} log p log p' ≫ 𝔖(d)·Y.*

**Pintz check.** Theorem 17 appears in Pintz's survey ["Landau's problems on primes", JTNB 21 (2009)](https://www.numdam.org/item/10.5802/jtnb.676.pdf). It reads: E'(X) ≪ X^ϑ with ϑ < 2/3, where E'(X) is the set of even n ≤ X with n ≠ p − p'. It is attributed to "J. P." and given **without proof, without size ranges and without a count of representations**. So it cannot be used as stated; the quantitative form above is unverified.
- Li–Liu (arXiv 2610.26756), Prop. 4.1, gives exactly this form: smooth weights with both primes ≤ X, h ≤ X/2, main term 𝔖(h)·I(h) with I ≥ X/4. But their bound N^{1/2}(log N)^{100} is **conditional** on quasi-RH (Θ < 11/12).
- Unconditionally, the Montgomery–Vaughan method gives a quantitative power saving for differences. The explicit exponents (Chen–Liu, Li, Lu) are proved for sums; that they transfer to differences is plausible but not checked.

**(D) is not proved. It gets stuck here.** Data from 126,386 record steps (R > 1000):
- D_k is not bounded by the previous few record increments: D_k − max(last 5 δ) reaches 139.
- At deep record steps (D > 60, 1816 of them), (w, R] still holds a median of 18 unused candidates y of the right parity, up to 56. For each of them w + y is composite.

So a deep record happens exactly when the history-determined unused set U satisfies "w + U contains no prime". Proving that this is rare is again the statement "primes do not avoid a set chosen by the algorithm". That is the same core obstruction as in A088643's hole problem.

**Net status.**
- Proved: Lemmas 1–5.
- Conditional theorem: weak Cramér ⇒ A055265 is a permutation.
- Unconditional proof ⇐ (D) [stuck, same core obstruction] + a quantitative difference exceptional set with exponent < 1 − θ [unverified unconditionally; conditionally available from Li–Liu].
