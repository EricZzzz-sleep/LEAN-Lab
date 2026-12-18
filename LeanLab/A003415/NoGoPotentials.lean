import LeanLab.A003415.Valuations

/-!
# Road C: Exact No-Go Theorems for Stepwise Additive-by-Prime Potentials

We formalize four exact Farkas No-Go certificates ruling out stepwise prime-additive Lyapunov
functions, both in general `inBox` and restricted to `ω(n) ≤ 3`:

* **No-Go Theorem C.1 (`no_completely_additive_lyapunov`):** There is no completely additive
  function `Φ : ℕ → ℝ` satisfying `Φ (arithDeriv n) < Φ n` for all `n ∈ inBox` with
  `arithDeriv n ∈ inBox`.
* **No-Go Theorem C.3 (`no_prime_additive_lyapunov`):** There is no function
  `w : ℕ → ℕ → ℝ` such that `Φ_w(n) = ∑ p ∈ n.primeFactors, w p (n.factorization p)` satisfies
  `Φ_w (arithDeriv n) < Φ_w n` for all `n ∈ inBox` with `arithDeriv n ∈ inBox`. Witnessed by
  25 exact edges (`certBank23`, total multiplicity `255276`, primes `≤ 23`).
* **No-Go Theorem C.4 (`no_completely_additive_lyapunov_omega_le_three`):** Even restricted to
  `ω(n) ≤ 3` and `ω(arithDeriv n) ≤ 3`, no completely additive function `Φ` strictly decreases on
  all reduced transitions. Witnessed by 7 exact edges (`certLinearOmega3`, total multiplicity `29`,
  primes `≤ 13`).
* **No-Go Theorem C.5 (`no_bank_omega_lyapunov_omega_le_three`):** Even restricted to
  `ω(n) ≤ 3` and `ω(arithDeriv n) ≤ 3`, there are no functions `w : ℕ → ℕ → ℝ` and `α : ℕ → ℝ`
  such that `Φ(n) = α (ω(n)) + ∑ p ∈ n.primeFactors, w p (n.factorization p)` strictly decreases
  on all reduced transitions. Witnessed by 62 exact edges (`certBankOmega3`, total multiplicity
  `463899`, 61 prime powers, primes `≤ 5347`), simultaneously balancing every prime power `(p, e)`
  and every `ω`-indicator `1, 2, 3`.
-/

namespace LeanLab.A003415

/-- The non-`p^p` region `ℛ = {n ≥ 2 : ∀ p prime, v_p(n) < p}`. -/
def inBox (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ p, p.Prime → n.factorization p < p

namespace NoGo

/-- Evaluate a list of `(p, e)` prime-power pairs to `∏ p^e`. -/
def evalPF (l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun pe ↦ pe.1 ^ pe.2).prod

/-- Product of the primes (radical) of a `(p, e)` list. -/
def radPF (l : List (ℕ × ℕ)) : ℕ :=
  (l.map Prod.fst).prod

/-- Numerator `B = ∑ e * (rad / p)` computed directly from a `(p, e)` list. -/
def bPF (l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun pe ↦ pe.2 * (radPF l / pe.1)).sum

/-- Decrement all exponents in `l` by 1 and drop zeros, then append `new`. -/
def tgtPF (src new : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (src.filterMap fun pe ↦ if 1 < pe.2 then some (pe.1, pe.2 - 1) else none) ++ new

/-- Boolean check that `l` is a valid prime-power factorization inside `inBox`. -/
def validPF (l : List (ℕ × ℕ)) : Bool :=
  !l.isEmpty && (l.map Prod.fst).Nodup &&
    l.all fun pe ↦ decide pe.1.Prime && 0 < pe.2 && pe.2 < pe.1

/-- Boolean check that `(src, new)` represents a valid edge `evalPF src ↦ evalPF (tgtPF src new)`
inside `inBox`. -/
def validEdge (src new : List (ℕ × ℕ)) : Bool :=
  validPF src && validPF new &&
    ((src.map Prod.fst) ++ (new.map Prod.fst)).Nodup &&
    (bPF src == evalPF new)

private theorem validPF_ne_nil {l : List (ℕ × ℕ)} (h : validPF l = true) : l ≠ [] := by
  simp only [validPF, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  exact h.1.1

private theorem validPF_nodup {l : List (ℕ × ℕ)} (h : validPF l = true) :
    (l.map Prod.fst).Nodup := by
  simp only [validPF, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

private theorem validPF_mem {l : List (ℕ × ℕ)} (h : validPF l = true)
    {pe : ℕ × ℕ} (hpe : pe ∈ l) : pe.1.Prime ∧ 0 < pe.2 ∧ pe.2 < pe.1 := by
  simp only [validPF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have := h.2 pe hpe
  exact ⟨this.1.1, this.1.2, this.2⟩

private theorem find?_eq_some_of_nodup {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup)
    {pe : ℕ × ℕ} (hmem : pe ∈ l) : l.find? (fun q ↦ q.1 == pe.1) = some pe := by
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp, ?_⟩
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
  refine ⟨l1, l2, rfl, fun q hq ↦ ?_⟩
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro heq
  rw [List.map_append, List.map_cons, List.nodup_append] at hnd
  exact hnd.2.2 pe.1 (List.mem_map.mpr ⟨q, hq, heq⟩) pe.1 (by simp) rfl

private theorem evalPF_pos_of_valid {l : List (ℕ × ℕ)} (h : validPF l = true) :
    0 < evalPF l := by
  unfold evalPF
  refine List.prod_pos fun x hx ↦ ?_
  obtain ⟨pe, hmem, rfl⟩ := List.mem_map.mp hx
  exact pow_pos (validPF_mem h hmem).1.pos pe.2

private theorem evalPF_ge_two_of_valid {l : List (ℕ × ℕ)} (h : validPF l = true) :
    2 ≤ evalPF l := by
  rcases l with _ | ⟨pe, rest⟩
  · exact absurd rfl (validPF_ne_nil h)
  · have hpe := validPF_mem h (by simp : pe ∈ pe :: rest)
    have h1 : 2 ≤ pe.1 ^ pe.2 :=
      le_trans hpe.1.two_le (Nat.le_self_pow (by omega) pe.1)
    have hrest : 0 < evalPF rest := by
      unfold evalPF
      refine List.prod_pos fun x hx ↦ ?_
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hx
      exact pow_pos (validPF_mem h (by simp [hqm])).1.pos q.2
    change 2 ≤ pe.1 ^ pe.2 * evalPF rest
    exact le_trans h1 (Nat.le_mul_of_pos_right _ hrest)

private theorem factorization_evalPF_aux {l : List (ℕ × ℕ)}
    (hnodup : (l.map Prod.fst).Nodup)
    (hall : ∀ pe ∈ l, pe.1.Prime ∧ 0 < pe.2) :
    ∀ p, (evalPF l).factorization p =
      match l.find? (fun pe ↦ pe.1 == p) with
      | some pe => pe.2
      | none => 0 := by
  induction l with
  | nil => intro p; simp [evalPF]
  | cons a rest ih =>
    intro p
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have ha : a.1.Prime ∧ 0 < a.2 := hall a (by simp)
    have hrest : ∀ pe ∈ rest, pe.1.Prime ∧ 0 < pe.2 := fun pe h ↦ hall pe (by simp [h])
    have hpos_r : evalPF rest ≠ 0 := by
      have : 0 < evalPF rest := by
        unfold evalPF
        refine List.prod_pos fun x hx ↦ ?_
        obtain ⟨pe, hm, rfl⟩ := List.mem_map.mp hx
        exact pow_pos (hrest pe hm).1.pos pe.2
      omega
    change (a.1 ^ a.2 * evalPF rest).factorization p = _
    rw [Nat.factorization_mul (pow_ne_zero _ ha.1.ne_zero) hpos_r, Finsupp.add_apply,
      ha.1.factorization_pow]
    by_cases hap : a.1 = p
    · subst hap
      simp only [Finsupp.single_eq_same, List.find?_cons, beq_self_eq_true]
      have hnone : rest.find? (fun pe ↦ pe.1 == a.1) = none := by
        rw [List.find?_eq_none]
        intro pe hpe
        simp only [beq_iff_eq]
        intro heq
        exact hnodup.1 (List.mem_map.mpr ⟨pe, hpe, heq⟩)
      rw [ih hnodup.2 hrest a.1, hnone, add_zero]
    · have hne_beq : (a.1 == p) = false := beq_false_of_ne hap
      simp only [Finsupp.single_eq_of_ne (Ne.symm hap), zero_add, List.find?_cons, hne_beq]
      exact ih hnodup.2 hrest p

private theorem primeFactors_evalPF {l : List (ℕ × ℕ)} (h : validPF l = true) :
    (evalPF l).primeFactors = (l.map Prod.fst).toFinset := by
  have hall : ∀ pe ∈ l, pe.1.Prime ∧ 0 < pe.2 := fun pe hpe ↦
    ⟨(validPF_mem h hpe).1, (validPF_mem h hpe).2.1⟩
  have hnd := validPF_nodup h
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (evalPF_pos_of_valid h).ne', List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hpos : 0 < (evalPF l).factorization p :=
      (hp.dvd_iff_one_le_factorization (evalPF_pos_of_valid h).ne').mp hdvd
    rw [factorization_evalPF_aux hnd hall p] at hpos
    cases hf : l.find? (fun pe ↦ pe.1 == p) with
    | none => simp [hf] at hpos
    | some pe =>
      exact ⟨pe, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  · rintro ⟨pe, hmem, rfl⟩
    have hpe := hall pe hmem
    refine ⟨hpe.1, ?_⟩
    rw [hpe.1.dvd_iff_one_le_factorization (evalPF_pos_of_valid h).ne',
      factorization_evalPF_aux hnd hall pe.1, find?_eq_some_of_nodup hnd hmem]
    exact hpe.2

private theorem inBox_evalPF {l : List (ℕ × ℕ)} (h : validPF l = true) : inBox (evalPF l) := by
  refine ⟨evalPF_ge_two_of_valid h, fun p hp ↦ ?_⟩
  have hall : ∀ pe ∈ l, pe.1.Prime ∧ 0 < pe.2 := fun pe hpe ↦
    ⟨(validPF_mem h hpe).1, (validPF_mem h hpe).2.1⟩
  rw [factorization_evalPF_aux (validPF_nodup h) hall p]
  cases hf : l.find? (fun pe ↦ pe.1 == p) with
  | none => exact hp.pos
  | some pe =>
    have hmem : pe ∈ l := List.mem_of_find?_eq_some hf
    have heq : pe.1 = p := by simpa using List.find?_some hf
    simpa [heq] using (validPF_mem h hmem).2.2

/-- For valid `l` and any additive commutative monoid `M`, summing `w p (v_p(evalPF l))` over
`(evalPF l).primeFactors` equals `(l.map fun pe ↦ w pe.1 pe.2).sum`. -/
private theorem sum_primeFactors_evalPF {M : Type*} [AddCommMonoid M]
    {l : List (ℕ × ℕ)} (h : validPF l = true) (w : ℕ → ℕ → M) :
    ∑ p ∈ (evalPF l).primeFactors, w p ((evalPF l).factorization p) =
      (l.map fun pe ↦ w pe.1 pe.2).sum := by
  have hall : ∀ pe ∈ l, pe.1.Prime ∧ 0 < pe.2 := fun pe hpe ↦
    ⟨(validPF_mem h hpe).1, (validPF_mem h hpe).2.1⟩
  have hnd := validPF_nodup h
  rw [primeFactors_evalPF h, List.sum_toFinset _ hnd, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun pe hmem ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [factorization_evalPF_aux hnd hall pe.1, find?_eq_some_of_nodup hnd hmem]

/-- `validEdge src new = true` implies `arithDeriv (evalPF src) = evalPF (tgtPF src new)`
and `validPF (tgtPF src new) = true`. -/
private theorem arithDeriv_evalPF_eq {src new : List (ℕ × ℕ)} (h : validEdge src new = true) :
    arithDeriv (evalPF src) = evalPF (tgtPF src new) ∧ validPF (tgtPF src new) = true := by
  simp only [validEdge, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsrc, hnew⟩, hdisj⟩, hBeq⟩ := h
  have hnd_src := validPF_nodup hsrc
  have hnd_new := validPF_nodup hnew
  -- Step 1: `validPF (tgtPF src new) = true`
  have hvalid_tgt : validPF (tgtPF src new) = true := by
    simp only [validPF, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [tgtPF, validPF_ne_nil hnew]
    · unfold tgtPF
      rw [List.map_append, List.nodup_append]
      rw [List.nodup_append] at hdisj
      have hsub : ∀ p ∈ (src.filterMap fun pe ↦
          if 1 < pe.2 then some (pe.1, pe.2 - 1) else none).map Prod.fst,
          p ∈ src.map Prod.fst := by
        intro p hp
        obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hp
        obtain ⟨pe, hpe, hif⟩ := List.mem_filterMap.mp hqm
        split_ifs at hif with hgt
        simp only [Option.some.injEq] at hif
        subst hif
        exact List.mem_map.mpr ⟨pe, hpe, rfl⟩
      refine ⟨?_, hnd_new, fun p hp q hq ↦ hdisj.2.2 p (hsub p hp) q hq⟩
      clear hdisj hnew hnd_new hBeq hsub hsrc
      induction src with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd_src
        simp only [List.filterMap_cons]
        split_ifs with hgt
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem ↦ ?_, ih hnd_src.2⟩
          obtain ⟨q, hqm, hqa⟩ := List.mem_map.mp hmem
          obtain ⟨pe, hpe, hif⟩ := List.mem_filterMap.mp hqm
          split_ifs at hif with hgt2
          simp only [Option.some.injEq] at hif
          subst hif
          exact hnd_src.1 (List.mem_map.mpr ⟨pe, hpe, hqa⟩)
        · exact ih hnd_src.2
    · intro pe hpe
      rcases List.mem_append.mp hpe with h1 | h2
      · obtain ⟨q, hq, hif⟩ := List.mem_filterMap.mp h1
        split_ifs at hif with hgt
        simp only [Option.some.injEq] at hif
        subst hif
        have hqv := validPF_mem hsrc hq
        exact ⟨⟨hqv.1, by omega⟩, by omega⟩
      · have hqv := validPF_mem hnew h2
        exact ⟨⟨hqv.1, hqv.2.1⟩, hqv.2.2⟩
  -- Step 2: `arithDeriv (evalPF src) = evalPF (tgtPF src new)`
  have hderiv : arithDeriv (evalPF src) = evalPF (tgtPF src new) := by
    let uPF (l : List (ℕ × ℕ)) : ℕ := (l.map fun pe ↦ pe.1 ^ (pe.2 - 1)).prod
    have hu_tgt : evalPF (tgtPF src new) = uPF src * evalPF new := by
      simp only [tgtPF, evalPF, List.map_append, List.prod_append]
      congr 1
      dsimp only [uPF]
      have hall_pos : ∀ pe ∈ src, 0 < pe.2 := fun pe hpe ↦ (validPF_mem hsrc hpe).2.1
      clear hvalid_tgt hBeq hdisj hnew hsrc hnd_src hnd_new
      induction src with
      | nil => simp
      | cons a rest ih =>
        simp only [List.filterMap_cons, List.map_cons, List.prod_cons]
        have ha : 0 < a.2 := hall_pos a (by simp)
        have hih := ih (fun pe h ↦ hall_pos pe (by simp [h]))
        split_ifs with hgt
        · simp only [List.map_cons, List.prod_cons, hih]
        · have ha1 : a.2 = 1 := by omega
          simp [ha1, hih]
    have hrad_eq : rad (evalPF src) = radPF src := by
      unfold rad radPF
      rw [primeFactors_evalPF hsrc, List.prod_toFinset _ hnd_src]
      simp [Function.comp_def]
    have hu_eq : excess (evalPF src) = uPF src := by
      have hmul : uPF src * radPF src = evalPF src := by
        dsimp only [uPF, radPF, evalPF]
        have hall_pos : ∀ pe ∈ src, 0 < pe.2 := fun pe hpe ↦ (validPF_mem hsrc hpe).2.1
        clear hrad_eq hu_tgt hvalid_tgt hBeq hdisj hnew hsrc hnd_src hnd_new
        induction src with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.prod_cons]
          have ha : 0 < a.2 := hall_pos a (by simp)
          have hih := ih (fun pe h ↦ hall_pos pe (by simp [h]))
          have hpow : a.1 ^ (a.2 - 1) * a.1 = a.1 ^ a.2 := by
            rw [← pow_succ, Nat.sub_add_cancel ha]
          calc
            a.1 ^ (a.2 - 1) * (rest.map fun pe ↦ pe.1 ^ (pe.2 - 1)).prod *
                (a.1 * (rest.map Prod.fst).prod)
              = (a.1 ^ (a.2 - 1) * a.1) *
                  ((rest.map fun pe ↦ pe.1 ^ (pe.2 - 1)).prod * (rest.map Prod.fst).prod) := by
                  ring
            _ = a.1 ^ a.2 * (rest.map fun pe ↦ pe.1 ^ pe.2).prod := by rw [hpow, hih]
      apply Nat.eq_of_mul_eq_mul_right (rad_pos (evalPF src))
      rw [excess_mul_rad (evalPF_pos_of_valid hsrc).ne', hrad_eq, hmul]
    have hB_eq : Bfactor (evalPF src) = bPF src := by
      unfold Bfactor bPF
      rw [hrad_eq]
      exact sum_primeFactors_evalPF hsrc (fun p e ↦ e * (radPF src / p))
    rw [arithDeriv_eq_excess_mul_Bfactor (evalPF_pos_of_valid hsrc).ne', hu_eq, hB_eq, hBeq, hu_tgt]
  exact ⟨hderiv, hvalid_tgt⟩

/-- Certificate 1 (9 edges, `X = 19`, total multiplicity `200`). -/
def certLinear19 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [ (48, [(2, 1), (7, 1)], [(3, 2)]),
    (44, [(3, 2)], [(2, 1)]),
    (31, [(3, 2), (5, 3), (17, 1)], [(2, 1), (13, 2)]),
    (25, [(2, 1), (3, 2), (5, 1), (13, 10)], [(7, 2), (17, 1)]),
    (22, [(7, 2), (13, 2), (19, 15)], [(5, 3), (17, 1)]),
    (10, [(2, 1), (11, 4), (13, 1), (17, 2)], [(3, 1), (5, 1), (7, 3)]),
    (9, [(5, 4), (7, 2)], [(2, 1), (19, 1)]),
    (6, [(2, 1), (3, 2), (5, 1), (7, 1), (17, 7)], [(19, 3)]),
    (5, [(5, 2), (13, 1), (19, 17)], [(2, 1), (7, 1), (11, 2)]) ]

/-- Certificate 2 (25 edges, `X = 23`, total multiplicity `255276`). -/
def certBank23 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [ (26683, [(3, 1), (5, 4), (19, 1)], [(2, 1), (13, 2)]),
    (25474, [(3, 2)], [(2, 1)]),
    (23079, [(2, 1), (3, 1), (7, 3), (11, 1)], [(5, 4)]),
    (22350, [(2, 1), (5, 2), (7, 1), (13, 2)], [(3, 2), (11, 2)]),
    (21268, [(2, 1), (5, 1), (23, 1)], [(3, 2), (19, 1)]),
    (16183, [(5, 1), (7, 4), (19, 2), (23, 2)], [(3, 1), (17, 3)]),
    (16183, [(5, 2), (11, 2), (17, 3), (19, 1)], [(2, 1), (3, 1), (7, 4)]),
    (13278, [(5, 1), (7, 2), (13, 1), (17, 1)], [(11, 1), (19, 1), (23, 1)]),
    (10156, [(3, 1), (7, 2), (11, 1), (17, 2)], [(2, 1), (5, 3), (13, 1)]),
    (9955, [(7, 4), (11, 1), (23, 1)], [(2, 1), (5, 4)]),
    (9955, [(2, 1), (5, 3), (11, 3), (13, 1), (19, 1)], [(7, 4), (17, 1)]),
    (9525, [(2, 1), (7, 1), (11, 2), (13, 1)], [(5, 1), (19, 2)]),
    (7524, [(3, 1), (5, 3), (7, 3), (11, 2), (13, 1)], [(2, 1), (23, 3)]),
    (6790, [(3, 2), (5, 3), (17, 1)], [(2, 1), (13, 2)]),
    (6658, [(3, 1), (5, 3), (11, 1), (13, 2)], [(7, 1), (19, 2)]),
    (6559, [(5, 3), (7, 1), (19, 1)], [(23, 2)]),
    (6351, [(2, 1), (3, 2), (5, 4), (17, 1), (23, 3)], [(11, 3), (19, 1)]),
    (5704, [(2, 1), (5, 3), (7, 2), (13, 1)], [(11, 3)]),
    (4465, [(3, 2), (5, 1), (13, 2), (17, 2)], [(7, 3), (11, 1)]),
    (2300, [(2, 1), (3, 1), (5, 2), (11, 1)], [(19, 1), (23, 1)]),
    (2100, [(2, 1), (5, 2), (7, 2), (11, 3), (17, 2)], [(3, 1), (13, 1), (23, 2)]),
    (1173, [(3, 1), (11, 2), (23, 3)], [(2, 1), (5, 1), (7, 2)]),
    (768, [(2, 1), (3, 1)], [(5, 1)]),
    (538, [(2, 1), (3, 2), (7, 2), (23, 1)], [(5, 1), (17, 2)]),
    (257, [(5, 2), (17, 1)], [(3, 1), (13, 1)]) ]

/-- Total weighted count of prime power `(p, e)` across a certificate's source or target lists. -/
def peWeight (cert : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (useTgt : Bool) (p e : ℕ) : ℕ :=
  (cert.map fun entry ↦
    let l := if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1
    if (p, e) ∈ l then entry.1 else 0).sum

/-- Total weighted exponent of prime `p` across a certificate's source or target lists. -/
def pExpWeight (cert : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (useTgt : Bool) (p : ℕ) : ℕ :=
  (cert.map fun entry ↦
    let l := if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1
    entry.1 * ((l.filter fun pe ↦ pe.1 == p).map Prod.snd).sum).sum

/-- Certificate 1 (9 edges, `X = 19`) has positive weights and valid `inBox` edges. -/
theorem certLinear19_valid :
    (certLinear19.all fun entry ↦ 0 < entry.1 && validEdge entry.2.1 entry.2.2) = true := by
  decide

/-- Certificate 1 balances every prime `p ≤ 19` (`∏ D(n_j)^m_j = ∏ n_j^m_j`). -/
theorem certLinear19_balanced :
    ([2, 3, 5, 7, 11, 13, 17, 19].all fun p ↦
      pExpWeight certLinear19 false p == pExpWeight certLinear19 true p) = true := by
  decide

/-- Certificate 1 uses only primes in `{2, 3, 5, 7, 11, 13, 17, 19}`. -/
theorem certLinear19_primes_mem :
    (certLinear19.all fun entry ↦
      (entry.2.1.all fun pe ↦ pe.1 ∈ [2, 3, 5, 7, 11, 13, 17, 19]) &&
      ((tgtPF entry.2.1 entry.2.2).all fun pe ↦
        pe.1 ∈ [2, 3, 5, 7, 11, 13, 17, 19])) = true := by
  decide

private theorem certBank23_valid :
    (certBank23.all fun entry ↦ 0 < entry.1 && validEdge entry.2.1 entry.2.2) = true := by
  decide

private theorem certBank23_balanced :
    ((List.range 24).all fun p ↦
      (List.range 24).all fun e ↦
        peWeight certBank23 false p e == peWeight certBank23 true p e) = true := by
  decide

private theorem certBank23_bounds :
    (certBank23.all fun entry ↦
      (entry.2.1.all fun pe ↦ pe.1 < 24 && pe.2 < 24) &&
      ((tgtPF entry.2.1 entry.2.2).all fun pe ↦ pe.1 < 24 && pe.2 < 24)) = true := by
  decide

private theorem list_map_sum_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x ↦ f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_mul_map_sum {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    c * (L.map f).sum = (L.map fun x ↦ c * f x).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private theorem list_map_sum_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy ↦ h y (by simp [hy]))

private theorem list_map_sum_lt {α : Type*} (L : List α) (f g : α → ℝ) (hne : L ≠ [])
    (h : ∀ x ∈ L, f x < g x) : (L.map f).sum < (L.map g).sum := by
  rcases L with _ | ⟨x, xs⟩
  · exact absurd rfl hne
  · simp only [List.map_cons, List.sum_cons]
    have hx : f x < g x := h x (by simp)
    have hxs : (xs.map f).sum ≤ (xs.map g).sum :=
      list_map_sum_le xs f g fun y hy ↦ le_of_lt (h y (by simp [hy]))
    linarith

private theorem sum_weighted_evalPF_eq_peWeight
    (cert : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (useTgt : Bool)
    (hvalid : ∀ entry ∈ cert,
      validPF (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1) = true)
    (hbnd : ∀ entry ∈ cert,
      ∀ pe ∈ (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1), pe.1 < 24 ∧ pe.2 < 24)
    (w : ℕ → ℕ → ℝ) :
    (cert.map fun entry ↦
      (entry.1 : ℝ) *
        ((if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1).map
          fun pe ↦ w pe.1 pe.2).sum).sum =
    ((List.range 24).map fun p ↦
      ((List.range 24).map fun e ↦ (peWeight cert useTgt p e : ℝ) * w p e).sum).sum := by
  have hsingle : ∀ l : List (ℕ × ℕ), validPF l = true →
      (∀ pe ∈ l, pe.1 < 24 ∧ pe.2 < 24) →
      (l.map fun pe ↦ w pe.1 pe.2).sum =
        ((List.range 24).map fun p ↦
          ((List.range 24).map fun e ↦ if (p, e) ∈ l then w p e else 0).sum).sum := by
    intro l hvl hbl
    have hnd : l.Nodup := List.Nodup.of_map Prod.fst (validPF_nodup hvl)
    clear hvl
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      have ha := hbl a (by simp)
      have hih := ih (fun pe h ↦ hbl pe (by simp [h])) hnd.2
      simp only [List.map_cons, List.sum_cons, hih]
      have hsplit : ∀ p e,
          (if (p, e) ∈ a :: rest then w p e else 0) =
            (if (p, e) = a then w p e else 0) + (if (p, e) ∈ rest then w p e else 0) := by
        intro p e
        by_cases heq : (p, e) = a
        · subst heq; simp [hnd.1]
        · simp [heq]
      simp_rw [hsplit]
      have hinner_add : ∀ p,
          ((List.range 24).map fun e ↦
            (if (p, e) = a then w p e else 0) + (if (p, e) ∈ rest then w p e else 0)).sum =
          ((List.range 24).map fun e ↦ if (p, e) = a then w p e else 0).sum +
          ((List.range 24).map fun e ↦ if (p, e) ∈ rest then w p e else 0).sum := fun p ↦
        list_map_sum_add (List.range 24) _ _
      simp_rw [hinner_add]
      rw [list_map_sum_add]
      congr 1
      have hdelta : ∀ (n k : ℕ) (f : ℕ → ℝ), k < n →
          ((List.range n).map fun x ↦ if x = k then f x else 0).sum = f k := by
        intro n k f hk
        have h1 : ((List.range n).map fun x ↦ if x = k then f x else 0).sum =
            ∑ x ∈ Finset.range n, if x = k then f x else 0 := by
          rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
        rw [h1, Finset.sum_ite_eq' (Finset.range n) k f]
        simp [Finset.mem_range.mpr hk]
      have hinner : ∀ p,
          ((List.range 24).map fun e ↦ if (p, e) = a then w p e else 0).sum =
            if p = a.1 then w p a.2 else 0 := by
        intro p
        by_cases hp : p = a.1
        · subst hp
          have hcond : ∀ e, ((a.1, e) = a) ↔ (e = a.2) := fun e ↦ by cases a; simp
          simp_rw [hcond]
          simpa using hdelta 24 a.2 (fun e ↦ w a.1 e) ha.2
        · have hfalse : ∀ e, (p, e) ≠ a := fun e h ↦ hp (congrArg Prod.fst h)
          simp [hp, hfalse]
      simp_rw [hinner]
      exact (hdelta 24 a.1 (fun p ↦ w p a.2) ha.1).symm
  induction cert with
  | nil => simp [peWeight]
  | cons entry rest ih =>
    have hv0 := hvalid entry (by simp)
    have hb0 := hbnd entry (by simp)
    have hih := ih (fun x hx ↦ hvalid x (by simp [hx])) (fun x hx ↦ hbnd x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, hih, hsingle _ hv0 hb0]
    rw [list_mul_map_sum]
    have hmul_inner : ∀ p,
        (entry.1 : ℝ) *
          ((List.range 24).map fun e ↦
            if (p, e) ∈ (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1)
            then w p e else 0).sum =
        ((List.range 24).map fun e ↦
          (entry.1 : ℝ) *
            (if (p, e) ∈ (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1)
            then w p e else 0)).sum := fun p ↦ list_mul_map_sum (List.range 24) _ _
    simp_rw [hmul_inner]
    rw [← list_map_sum_add]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    rw [← list_map_sum_add]
    refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
    simp only [peWeight, List.map_cons, List.sum_cons, Nat.cast_add]
    split_ifs <;> ring

/-! ### Certificates for `ω ≤ 3` (Theorems C.4 and C.5) -/

private theorem primeFactors_card_evalPF {l : List (ℕ × ℕ)} (h : validPF l = true) :
    (evalPF l).primeFactors.card = l.length := by
  rw [primeFactors_evalPF h, List.toFinset_card_of_nodup (validPF_nodup h), List.length_map]

/-- Small primes up to 73 (whose next prime `79` satisfies `79^2 = 6241 > 5347`). -/
def smallPrimes73 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

/-- Fast primality check valid for all `n < 6241 = 79^2`. -/
def isPrime6241 (n : ℕ) : Bool :=
  2 ≤ n && n < 6241 &&
    smallPrimes73.all fun d ↦ d == n || n % d != 0

private theorem smallPrimes73_complete :
    ((List.range 79).all fun d ↦ !decide d.Prime || d ∈ smallPrimes73) = true := by
  decide

private theorem prime_of_isPrime6241 {n : ℕ} (h : isPrime6241 n = true) : n.Prime := by
  simp only [isPrime6241, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hn2, hnlt⟩, hdiv⟩ := h
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_sq : n.minFac * n.minFac ≤ n ∨ n.minFac = n := by
    by_cases h1 : n.Prime
    · exact Or.inr (Nat.Prime.minFac_eq h1)
    · left
      have := Nat.minFac_sq_le_self (by omega) h1
      simpa [sq] using this
  rcases hmf_sq with hsq | heq
  · have hmf_lt79 : n.minFac < 79 := by nlinarith
    have hchk := List.all_eq_true.mp smallPrimes73_complete n.minFac
      (List.mem_range.mpr hmf_lt79)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hchk
    have hmem : n.minFac ∈ smallPrimes73 := hchk.resolve_left (not_not.mpr hmf_prime)
    rcases hdiv n.minFac hmem with heq | hmod
    · exact heq ▸ hmf_prime
    · exact absurd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)) hmod
  · exact heq ▸ hmf_prime

/-- Fast `validPF` using `isPrime6241` for rapid kernel checking up to `p ≤ 5347`. -/
def fastValidPF (l : List (ℕ × ℕ)) : Bool :=
  !l.isEmpty && (l.map Prod.fst).Nodup &&
    l.all fun pe ↦ isPrime6241 pe.1 && 0 < pe.2 && pe.2 < pe.1

/-- Fast `validEdge` using `fastValidPF`. -/
def fastValidEdge (src new : List (ℕ × ℕ)) : Bool :=
  fastValidPF src && fastValidPF new &&
    ((src.map Prod.fst) ++ (new.map Prod.fst)).Nodup &&
    (bPF src == evalPF new)

private theorem validPF_of_fastValidPF {l : List (ℕ × ℕ)} (h : fastValidPF l = true) :
    validPF l = true := by
  simp only [fastValidPF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [validPF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨h.1, fun pe hpe ↦ ?_⟩
  have h1 := h.2 pe hpe
  exact ⟨⟨prime_of_isPrime6241 h1.1.1, h1.1.2⟩, h1.2⟩

private theorem validEdge_of_fastValidEdge {src new : List (ℕ × ℕ)}
    (h : fastValidEdge src new = true) : validEdge src new = true := by
  simp only [fastValidEdge, Bool.and_eq_true] at h
  simp only [validEdge, Bool.and_eq_true]
  exact ⟨⟨⟨validPF_of_fastValidPF h.1.1.1, validPF_of_fastValidPF h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- **Certificate 3 (Theorem C.4, 7 edges, `ω ≤ 3`, primes `≤ 13`):**
Every edge has `ω(src) ≤ 3` and `ω(tgt) ≤ 3`, and every prime exponent balances identically. -/
def certLinearOmega3 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [ (10, [(3, 2)], [(2, 1)]),
    (5, [(2, 1), (5, 2)], [(3, 2)]),
    (4, [(5, 1), (13, 10)], [(3, 2), (7, 1)]),
    (4, [(2, 1), (3, 2), (11, 8)], [(5, 3)]),
    (3, [(3, 2), (5, 4), (7, 1)], [(13, 2)]),
    (2, [(2, 1), (3, 2), (13, 5)], [(11, 2)]),
    (1, [(7, 6)], [(2, 1), (3, 1)]) ]

private theorem certLinearOmega3_valid :
    (certLinearOmega3.all fun entry ↦
      0 < entry.1 && validEdge entry.2.1 entry.2.2 &&
      entry.2.1.length ≤ 3 && (tgtPF entry.2.1 entry.2.2).length ≤ 3) = true := by
  decide

private theorem certLinearOmega3_balanced :
    ([2, 3, 5, 7, 11, 13].all fun p ↦
      pExpWeight certLinearOmega3 false p == pExpWeight certLinearOmega3 true p) = true := by
  decide

private theorem certLinearOmega3_primes_mem :
    (certLinearOmega3.all fun entry ↦
      (entry.2.1.all fun pe ↦ pe.1 ∈ [2, 3, 5, 7, 11, 13]) &&
      ((tgtPF entry.2.1 entry.2.2).all fun pe ↦ pe.1 ∈ [2, 3, 5, 7, 11, 13])) = true := by
  decide

private theorem sum_weighted_linear_eq_pExpWeight
    (cert : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (P : List ℕ) (hPnd : P.Nodup)
    (useTgt : Bool)
    (hvalid : ∀ entry ∈ cert,
      validPF (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1) = true)
    (hmem : ∀ entry ∈ cert,
      ∀ pe ∈ (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1), pe.1 ∈ P)
    (c : ℕ → ℝ) :
    (cert.map fun entry ↦
      (entry.1 : ℝ) *
        ((if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1).map
          fun pe ↦ (pe.2 : ℝ) * c pe.1).sum).sum =
    (P.map fun p ↦ (pExpWeight cert useTgt p : ℝ) * c p).sum := by
  have hdelta : ∀ (k : ℕ) (f : ℕ → ℝ), k ∈ P →
      (P.map fun x ↦ if x = k then f x else 0).sum = f k := by
    intro k f hk
    have h1 : (P.map fun x ↦ if x = k then f x else 0).sum =
        ∑ x ∈ P.toFinset, if x = k then f x else 0 := by
      rw [← List.sum_toFinset _ hPnd]
    rw [h1, Finset.sum_ite_eq' P.toFinset k f]
    simp [List.mem_toFinset.mpr hk]
  have hsingle : ∀ l : List (ℕ × ℕ), validPF l = true → (∀ pe ∈ l, pe.1 ∈ P) →
      (l.map fun pe ↦ (pe.2 : ℝ) * c pe.1).sum =
        (P.map fun p ↦
          (((l.filter fun pe ↦ pe.1 == p).map Prod.snd).sum : ℝ) * c p).sum := by
    intro l hvl hml
    clear hvl
    induction l with
    | nil => simp
    | cons a rest ih =>
      have ha : a.1 ∈ P := hml a (by simp)
      have hih := ih (fun pe h ↦ hml pe (by simp [h]))
      simp only [List.map_cons, List.sum_cons, hih]
      have hstep : ∀ p,
          ((((a :: rest).filter fun pe ↦ pe.1 == p).map Prod.snd).sum : ℝ) * c p =
          (if p = a.1 then (a.2 : ℝ) * c p else 0) +
          (((rest.filter fun pe ↦ pe.1 == p).map Prod.snd).sum : ℝ) * c p := by
        intro p
        simp only [List.filter_cons]
        by_cases hp : p = a.1
        · subst hp
          simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_add]
          ring
        · have hne : (a.1 == p) = false := beq_false_of_ne (Ne.symm hp)
          simp [hne, hp]
      simp_rw [hstep]
      rw [list_map_sum_add, hdelta a.1 (fun p ↦ (a.2 : ℝ) * c p) ha]
  induction cert with
  | nil => simp [pExpWeight]
  | cons entry rest ih =>
    have hv0 := hvalid entry (by simp)
    have hm0 := hmem entry (by simp)
    have hih := ih (fun x hx ↦ hvalid x (by simp [hx])) (fun x hx ↦ hmem x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, hih, hsingle _ hv0 hm0]
    rw [list_mul_map_sum, ← list_map_sum_add]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    simp only [pExpWeight, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    ring

/-- **Certificate 4 (Theorem C.5, 62 edges, `ω ∈ {2, 3}`, primes `≤ 5347`):**
Every edge has `ω(src), ω(tgt) ∈ {2, 3}`, and every prime power `(p, e)` AND every `ω`-indicator
(`1, 2, 3`) balances identically with total weight `463899`. -/
def certBankOmega3 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [ (44177, [(3, 2), (5, 4), (5347, 1)], [(7, 6)]),
    (25719, [(2, 1), (7, 3), (47, 1)], [(5, 4)]),
    (25622, [(2, 1), (3, 2), (5, 2)], [(47, 1)]),
    (21432, [(3, 2), (5, 1), (7, 1)], [(2, 1), (53, 1)]),
    (20736, [(7, 4), (11, 1), (23, 1)], [(2, 1), (5, 4)]),
    (20736, [(3, 2), (7, 3)], [(23, 1)]),
    (20694, [(3, 1), (5, 1), (7, 6)], [(2, 1), (73, 1)]),
    (20376, [(3, 1), (7, 5)], [(2, 1), (11, 1)]),
    (19432, [(3, 1), (7, 2), (821, 1)], [(2, 1), (5347, 1)]),
    (18344, [(7, 6), (103, 1)], [(5, 4)]),
    (16394, [(3, 1), (5, 2), (7, 4)], [(137, 1)]),
    (16281, [(5, 3), (7, 1), (53, 1)], [(3, 2), (157, 1)]),
    (16281, [(2, 1), (5, 3), (157, 1)], [(3, 2), (193, 1)]),
    (16281, [(5, 3), (11, 1), (193, 1)], [(3, 2), (821, 1)]),
    (13479, [(7, 5), (13, 1), (73, 1)], [(5347, 1)]),
    (13193, [(2, 1), (7, 2), (83, 1)], [(3, 2), (103, 1)]),
    (13090, [(2, 1), (7, 2), (137, 1)], [(3, 2), (13, 2)]),
    (12756, [(3, 1), (5, 4), (7, 1)], [(2, 1), (67, 1)]),
    (12601, [(2, 1), (5, 3), (67, 1)], [(3, 2), (83, 1)]),
    (10958, [(2, 1), (5, 4), (3701, 1)], [(3, 2), (5347, 1)]),
    (10089, [(2, 1), (5, 1), (7, 5)], [(3, 2), (11, 1)]),
    (7347, [(3, 1), (5, 2), (17, 1)], [(2, 1), (101, 1)]),
    (7347, [(5, 2), (13, 2), (101, 1)], [(3701, 1)]),
    (6755, [(3, 1), (5, 3), (73, 1)], [(17, 1), (61, 1)]),
    (6755, [(3, 1), (5, 2), (61, 1)], [(2, 1), (7, 3)]),
    (5217, [(3, 1), (5, 1), (7, 2)], [(2, 1), (43, 1)]),
    (5151, [(2, 1), (13, 2), (53, 1)], [(3, 2), (103, 1)]),
    (3708, [(2, 1), (11, 3), (109, 1)], [(3, 1), (5, 4)]),
    (3708, [(5, 1), (7, 3), (43, 1)], [(3, 2), (109, 1)]),
    (3611, [(3, 2), (5, 1), (19, 1)], [(2, 1), (131, 1)]),
    (3611, [(3, 2), (11, 2), (131, 1)], [(3701, 1)]),
    (3151, [(2, 1), (7, 4), (1039, 1)], [(19, 1), (821, 1)]),
    (3151, [(2, 1), (7, 4), (761, 1)], [(11, 1), (1039, 1)]),
    (3151, [(3, 1), (5, 2), (137, 1)], [(2, 1), (761, 1)]),
    (1969, [(5, 1), (7, 6), (71, 1)], [(2, 1), (11, 3)]),
    (1431, [(2, 1), (7, 6), (4973, 1)], [(11, 3), (71, 1)]),
    (1431, [(3, 1), (7, 6), (397, 1)], [(2, 1), (4973, 1)]),
    (1431, [(2, 1), (5, 2), (43, 1)], [(397, 1)]),
    (592, [(3, 1), (5, 1), (17, 2)], [(2, 1), (83, 1)]),
    (592, [(3, 1), (7, 4), (13, 2)], [(17, 2)]),
    (460, [(2, 1), (5, 1), (1733, 1)], [(3, 2), (19, 1), (71, 1)]),
    (460, [(5, 3), (11, 1), (409, 1)], [(3, 2), (1733, 1)]),
    (460, [(3, 1), (5, 2), (73, 1)], [(2, 1), (409, 1)]),
    (308, [(2, 1), (3, 2), (2767, 1)], [(5, 4), (31, 1)]),
    (308, [(2, 1), (7, 6), (2311, 1)], [(3, 1), (11, 4)]),
    (308, [(2, 1), (5, 2), (593, 1)], [(5347, 1)]),
    (308, [(5, 1), (7, 3), (241, 1)], [(3, 2), (593, 1)]),
    (308, [(3, 1), (5, 4), (271, 1)], [(2, 1), (2311, 1)]),
    (308, [(3, 1), (5, 4), (31, 1)], [(2, 1), (271, 1)]),
    (308, [(5, 1), (7, 3), (97, 1)], [(3, 2), (241, 1)]),
    (308, [(3, 1), (7, 1), (11, 4)], [(2, 1), (97, 1)]),
    (155, [(5, 1), (7, 5), (1123, 1)], [(13, 1), (2767, 1)]),
    (155, [(5, 4), (7, 1), (67, 1)], [(2, 1), (1123, 1)]),
    (153, [(3, 1), (7, 3), (1901, 1)], [(11, 1), (2767, 1)]),
    (153, [(3, 1), (7, 4), (199, 1)], [(2, 1), (1901, 1)]),
    (153, [(2, 1), (5, 4), (137, 1)], [(3, 2), (199, 1)]),
    (97, [(2, 1), (5, 1), (59, 1)], [(3, 2), (47, 1)]),
    (97, [(3, 1), (5, 1), (11, 2)], [(2, 1), (59, 1)]),
    (78, [(2, 1), (5, 1), (617, 1)], [(3, 2), (13, 1), (37, 1)]),
    (78, [(3, 1), (5, 3), (43, 1)], [(617, 1)]),
    (78, [(3, 1), (7, 5), (41, 1)], [(13, 1), (71, 1)]),
    (78, [(3, 1), (5, 3), (37, 1)], [(13, 1), (41, 1)]) ]

/-- Exact 61-element prime-power universe appearing in `certBankOmega3`. -/
def peListBankOmega3 : List (ℕ × ℕ) :=
  [ (2, 1), (3, 1), (3, 2), (5, 1), (5, 2), (5, 3), (5, 4),
    (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6),
    (11, 1), (11, 2), (11, 3), (11, 4), (13, 1), (13, 2), (17, 1), (17, 2),
    (19, 1), (23, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1),
    (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (83, 1), (97, 1), (101, 1),
    (103, 1), (109, 1), (131, 1), (137, 1), (157, 1), (193, 1), (199, 1),
    (241, 1), (271, 1), (397, 1), (409, 1), (593, 1), (617, 1), (761, 1),
    (821, 1), (1039, 1), (1123, 1), (1733, 1), (1901, 1), (2311, 1),
    (2767, 1), (3701, 1), (4973, 1), (5347, 1) ]

/-- Pure-`Bool` membership test on `List (ℕ × ℕ)` (avoids `Decidable` proof-term overhead). -/
def memPE (l : List (ℕ × ℕ)) (pe : ℕ × ℕ) : Bool :=
  l.any fun q ↦ q.1 == pe.1 && q.2 == pe.2

private theorem memPE_iff (l : List (ℕ × ℕ)) (pe : ℕ × ℕ) :
    memPE l pe = true ↔ pe ∈ l := by
  simp only [memPE, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    have : q = pe := Prod.ext h1 h2
    exact this ▸ hq
  · intro h
    exact ⟨pe, h, rfl, rfl⟩

/-- Pure-`Bool` version of `peWeight` for rapid kernel `decide` on larger certificates. -/
def peWeightB (cert : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (useTgt : Bool) (p e : ℕ) : ℕ :=
  (cert.map fun entry ↦
    let l := if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1
    if memPE l (p, e) then entry.1 else 0).sum

private theorem peWeightB_eq_peWeight (cert : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (useTgt : Bool) (p e : ℕ) :
    peWeightB cert useTgt p e = peWeight cert useTgt p e := by
  unfold peWeightB peWeight
  refine congrArg List.sum (List.map_congr_left fun entry _ ↦ ?_)
  dsimp only
  by_cases h : (p, e) ∈ (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1)
  · simp [h, (memPE_iff _ _).mpr h]
  · have hf : memPE (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1) (p, e) = false := by
      cases hc : memPE (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1) (p, e)
      · rfl
      · exact absurd ((memPE_iff _ _).mp hc) h
    simp [h, hf]

/-- Pure-`Bool` strict lexicographic order on `ℕ × ℕ` for linear-time `Nodup` checking. -/
def ltPE (a b : ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Linear-time check that a list of pairs is strictly increasing in `ltPE`. -/
def isSortedPE : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => ltPE a b && isSortedPE (b :: rest)

private theorem ltPE_trans {a b c : ℕ × ℕ} (h1 : ltPE a b = true) (h2 : ltPE b c = true) :
    ltPE a c = true := by
  simp only [ltPE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
  omega

private theorem ltPE_ne {a b : ℕ × ℕ} (h : ltPE a b = true) : a ≠ b := by
  intro heq; subst heq
  simp only [ltPE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

private theorem nodup_of_isSortedPE : ∀ l : List (ℕ × ℕ), isSortedPE l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    simp only [isSortedPE, Bool.and_eq_true] at h
    have hrest := nodup_of_isSortedPE (b :: rest) h.2
    rw [List.nodup_cons]
    refine ⟨?_, hrest⟩
    have hgt : ∀ c ∈ b :: rest, ltPE a c = true := by
      have hchain : ∀ (x : ℕ × ℕ) (xs : List (ℕ × ℕ)),
          isSortedPE (x :: xs) = true → ∀ y ∈ x :: xs, y = x ∨ ltPE x y = true := by
        intro x xs
        induction xs generalizing x with
        | nil => intro _ y hy; left; simpa using hy
        | cons z zs ih =>
          intro hs y hy
          simp only [isSortedPE, Bool.and_eq_true] at hs
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inl rfl
          · right
            rcases ih z hs.2 y hy' with rfl | hzy
            · exact hs.1
            · exact ltPE_trans hs.1 hzy
      intro c hc
      rcases hchain b rest h.2 c hc with rfl | hbc
      · exact h.1
      · exact ltPE_trans h.1 hbc
    intro ha
    exact ltPE_ne (hgt a ha) rfl

/-- Total weighted count of entries whose source/target has exactly `k` prime factors. -/
def omegaWeight (cert : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (useTgt : Bool) (k : ℕ) : ℕ :=
  (cert.map fun entry ↦
    let l := if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1
    if l.length == k then entry.1 else 0).sum

private theorem certBankOmega3_valid :
    (certBankOmega3.all fun entry ↦
      0 < entry.1 && fastValidEdge entry.2.1 entry.2.2 &&
      entry.2.1.length ≤ 3 && (tgtPF entry.2.1 entry.2.2).length ≤ 3) = true := by
  decide

private theorem peListBankOmega3_sorted : isSortedPE peListBankOmega3 = true := by
  decide

private theorem peListBankOmega3_nodup : peListBankOmega3.Nodup :=
  nodup_of_isSortedPE peListBankOmega3 peListBankOmega3_sorted

private theorem certBankOmega3_mem_pe :
    (certBankOmega3.all fun entry ↦
      (entry.2.1.all fun pe ↦ memPE peListBankOmega3 pe) &&
      ((tgtPF entry.2.1 entry.2.2).all fun pe ↦ memPE peListBankOmega3 pe)) = true := by
  decide

private theorem certBankOmega3_pe_balanced :
    (peListBankOmega3.all fun pe ↦
      peWeightB certBankOmega3 false pe.1 pe.2 ==
      peWeightB certBankOmega3 true pe.1 pe.2) = true := by
  decide

private theorem certBankOmega3_omega_balanced :
    ([1, 2, 3].all fun k ↦
      omegaWeight certBankOmega3 false k == omegaWeight certBankOmega3 true k) = true := by
  decide

private theorem sum_weighted_evalPF_eq_peWeight_over
    (cert : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (U : List (ℕ × ℕ)) (hUnd : U.Nodup)
    (useTgt : Bool)
    (hvalid : ∀ entry ∈ cert,
      validPF (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1) = true)
    (hmem : ∀ entry ∈ cert,
      ∀ pe ∈ (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1), pe ∈ U)
    (w : ℕ → ℕ → ℝ) :
    (cert.map fun entry ↦
      (entry.1 : ℝ) *
        ((if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1).map
          fun pe ↦ w pe.1 pe.2).sum).sum =
    (U.map fun pe ↦ (peWeight cert useTgt pe.1 pe.2 : ℝ) * w pe.1 pe.2).sum := by
  have hdelta : ∀ (a : ℕ × ℕ) (f : ℕ × ℕ → ℝ), a ∈ U →
      (U.map fun x ↦ if x = a then f x else 0).sum = f a := by
    intro a f ha
    have h1 : (U.map fun x ↦ if x = a then f x else 0).sum =
        ∑ x ∈ U.toFinset, if x = a then f x else 0 := by
      rw [← List.sum_toFinset _ hUnd]
    rw [h1, Finset.sum_ite_eq' U.toFinset a f]
    simp [List.mem_toFinset.mpr ha]
  have hsingle : ∀ l : List (ℕ × ℕ), validPF l = true → (∀ pe ∈ l, pe ∈ U) →
      (l.map fun pe ↦ w pe.1 pe.2).sum =
        (U.map fun pe ↦ if pe ∈ l then w pe.1 pe.2 else 0).sum := by
    intro l hvl hml
    have hnd : l.Nodup := List.Nodup.of_map Prod.fst (validPF_nodup hvl)
    clear hvl
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      have ha : a ∈ U := hml a (by simp)
      have hih := ih (fun pe h ↦ hml pe (by simp [h])) hnd.2
      simp only [List.map_cons, List.sum_cons, hih]
      have hsplit : ∀ pe,
          (if pe ∈ a :: rest then w pe.1 pe.2 else 0) =
            (if pe = a then w pe.1 pe.2 else 0) + (if pe ∈ rest then w pe.1 pe.2 else 0) := by
        intro pe
        by_cases heq : pe = a
        · subst heq; simp [hnd.1]
        · simp [heq]
      simp_rw [hsplit]
      rw [list_map_sum_add, hdelta a (fun pe ↦ w pe.1 pe.2) ha]
  induction cert with
  | nil => simp [peWeight]
  | cons entry rest ih =>
    have hv0 := hvalid entry (by simp)
    have hm0 := hmem entry (by simp)
    have hih := ih (fun x hx ↦ hvalid x (by simp [hx])) (fun x hx ↦ hmem x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, hih, hsingle _ hv0 hm0]
    rw [list_mul_map_sum, ← list_map_sum_add]
    refine congrArg List.sum (List.map_congr_left fun pe _ ↦ ?_)
    simp only [peWeight, List.map_cons, List.sum_cons, Nat.cast_add]
    split_ifs <;> ring

private theorem sum_weighted_omega_eq_omegaWeight
    (cert : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (useTgt : Bool)
    (hbnd : ∀ entry ∈ cert,
      let l := if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1
      1 ≤ l.length ∧ l.length ≤ 3)
    (α : ℕ → ℝ) :
    (cert.map fun entry ↦
      (entry.1 : ℝ) *
        α (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1).length).sum =
    (([1, 2, 3] : List ℕ).map fun k ↦ (omegaWeight cert useTgt k : ℝ) * α k).sum := by
  induction cert with
  | nil => simp [omegaWeight]
  | cons entry rest ih =>
    have hb0 := hbnd entry (by simp)
    have hih := ih (fun x hx ↦ hbnd x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, hih]
    have hlen_cases :
        (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1).length = 1 ∨
        (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1).length = 2 ∨
        (if useTgt then tgtPF entry.2.1 entry.2.2 else entry.2.1).length = 3 := by
      dsimp only at hb0
      omega
    rcases hlen_cases with h | h | h <;>
      simp only [omegaWeight, List.map_cons, List.sum_cons, h, beq_iff_eq,
        List.map_nil, List.sum_nil, Nat.cast_add] <;>
      norm_num <;> ring

end NoGo

/-- **Road C No-Go Theorem C.3:** There is **no** function `w : ℕ → ℕ → ℝ` such that
`Φ_w(n) = ∑ p ∈ n.primeFactors, w p (n.factorization p)` strictly decreases on every
step `n ↦ arithDeriv n` inside `inBox` (`ℛ ∩ D⁻¹(ℛ)`). -/
theorem no_prime_additive_lyapunov (w : ℕ → ℕ → ℝ) :
    ¬ ∀ n, inBox n → inBox (arithDeriv n) →
      (∑ p ∈ (arithDeriv n).primeFactors, w p ((arithDeriv n).factorization p)) <
        (∑ p ∈ n.primeFactors, w p (n.factorization p)) := by
  intro hdec
  have hall_valid : ∀ entry ∈ NoGo.certBank23,
      0 < entry.1 ∧ NoGo.validEdge entry.2.1 entry.2.2 = true := by
    intro entry hentry
    have hv := List.all_eq_true.mp NoGo.certBank23_valid entry hentry
    simpa [Bool.and_eq_true] using hv
  have hall_bnd : ∀ entry ∈ NoGo.certBank23,
      (∀ pe ∈ entry.2.1, pe.1 < 24 ∧ pe.2 < 24) ∧
      (∀ pe ∈ NoGo.tgtPF entry.2.1 entry.2.2, pe.1 < 24 ∧ pe.2 < 24) := by
    intro entry hentry
    have hb := List.all_eq_true.mp NoGo.certBank23_bounds entry hentry
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
    exact ⟨fun pe h ↦ by simpa using hb.1 pe h, fun pe h ↦ by simpa using hb.2 pe h⟩
  -- Strictly negative weighted sum of `Φ (D n) - Φ n`
  have hlt :
      (NoGo.certBank23.map fun entry ↦
        (entry.1 : ℝ) *
          ((NoGo.tgtPF entry.2.1 entry.2.2).map fun pe ↦ w pe.1 pe.2).sum).sum <
      (NoGo.certBank23.map fun entry ↦
        (entry.1 : ℝ) *
          (entry.2.1.map fun pe ↦ w pe.1 pe.2).sum).sum := by
    have hstep_lt : ∀ entry ∈ NoGo.certBank23,
        (entry.1 : ℝ) * ((NoGo.tgtPF entry.2.1 entry.2.2).map fun pe ↦ w pe.1 pe.2).sum <
        (entry.1 : ℝ) * (entry.2.1.map fun pe ↦ w pe.1 pe.2).sum := by
      intro entry hentry
      obtain ⟨hm_pos, hedge⟩ := hall_valid entry hentry
      have hsrc_v : NoGo.validPF entry.2.1 = true := by
        simp only [NoGo.validEdge, Bool.and_eq_true] at hedge
        exact hedge.1.1.1
      obtain ⟨hderiv, htgt_v⟩ := NoGo.arithDeriv_evalPF_eq hedge
      have hbox_s : inBox (NoGo.evalPF entry.2.1) := NoGo.inBox_evalPF hsrc_v
      have hbox_t : inBox (arithDeriv (NoGo.evalPF entry.2.1)) :=
        hderiv ▸ NoGo.inBox_evalPF htgt_v
      have hlt_n := hdec (NoGo.evalPF entry.2.1) hbox_s hbox_t
      rw [hderiv, NoGo.sum_primeFactors_evalPF htgt_v, NoGo.sum_primeFactors_evalPF hsrc_v] at hlt_n
      exact mul_lt_mul_of_pos_left hlt_n (Nat.cast_pos.mpr hm_pos)
    exact NoGo.list_map_sum_lt NoGo.certBank23 _ _ (by decide) hstep_lt
  -- Yet the two weighted sums are IDENTICALLY EQUAL by Certificate 2!
  have heq :
      (NoGo.certBank23.map fun entry ↦
        (entry.1 : ℝ) *
          ((NoGo.tgtPF entry.2.1 entry.2.2).map fun pe ↦ w pe.1 pe.2).sum).sum =
      (NoGo.certBank23.map fun entry ↦
        (entry.1 : ℝ) *
          (entry.2.1.map fun pe ↦ w pe.1 pe.2).sum).sum := by
    have htrue := NoGo.sum_weighted_evalPF_eq_peWeight NoGo.certBank23 true
      (fun entry h ↦ (NoGo.arithDeriv_evalPF_eq (hall_valid entry h).2).2)
      (fun entry h ↦ (hall_bnd entry h).2) w
    have hfalse := NoGo.sum_weighted_evalPF_eq_peWeight NoGo.certBank23 false
      (fun entry h ↦ by
        have := (hall_valid entry h).2
        simp only [NoGo.validEdge, Bool.and_eq_true] at this
        exact this.1.1.1)
      (fun entry h ↦ (hall_bnd entry h).1) w
    simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
    rw [htrue, hfalse]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hbal := List.all_eq_true.mp NoGo.certBank23_balanced p hp
    have hbal2 := List.all_eq_true.mp hbal e he
    simp only [beq_iff_eq] at hbal2
    rw [hbal2]
  linarith

/-- **Road C No-Go Theorem C.1:** There is **no** completely additive function `Φ : ℕ → ℝ`
(`Φ (a * b) = Φ a + Φ b` for `a ≠ 0, b ≠ 0`) that strictly decreases on every step
`n ↦ arithDeriv n` inside `inBox`. -/
theorem no_completely_additive_lyapunov (Φ : ℕ → ℝ)
    (hadd : ∀ a b, a ≠ 0 → b ≠ 0 → Φ (a * b) = Φ a + Φ b) :
    ¬ ∀ n, inBox n → inBox (arithDeriv n) → Φ (arithDeriv n) < Φ n := by
  intro hdec
  have hrep : ∀ n : ℕ, n ≠ 0 →
      Φ n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Φ p := by
    intro n hn
    have hpow : ∀ (p k : ℕ), p ≠ 0 → Φ (p ^ k) = (k : ℝ) * Φ p := by
      intro p k hp
      induction k with
      | zero =>
        have h1 : Φ 1 = Φ 1 + Φ 1 := by simpa using hadd 1 1 one_ne_zero one_ne_zero
        simp; linarith
      | succ k ih =>
        rw [pow_succ, hadd (p ^ k) p (pow_ne_zero k hp) hp, ih]
        push_cast; ring
    have hprod_add : ∀ (s : Finset ℕ) (g : ℕ → ℕ),
        (∀ x ∈ s, g x ≠ 0) → Φ (∏ x ∈ s, g x) = ∑ x ∈ s, Φ (g x) := by
      intro s g hg
      classical
      induction s using Finset.induction_on with
      | empty =>
        have h1 : Φ 1 = Φ 1 + Φ 1 := by simpa using hadd 1 1 one_ne_zero one_ne_zero
        simp; linarith
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          hadd _ _ (hg a (by simp)) (Finset.prod_ne_zero_iff.mpr fun x hx ↦ hg x (by simp [hx])),
          ih (fun x hx ↦ hg x (by simp [hx]))]
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have hrew : Φ n = Φ (∏ p ∈ n.primeFactors, p ^ n.factorization p) := congrArg Φ hfac.symm
    rw [hrew, hprod_add n.primeFactors (fun p ↦ p ^ n.factorization p)
      (fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    refine Finset.sum_congr rfl fun p hp ↦
      hpow p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
  apply no_prime_additive_lyapunov (fun p e ↦ (e : ℝ) * Φ p)
  intro n hbn hbdn
  have hn0 : n ≠ 0 := by have := hbn.1; omega
  have hdn0 : arithDeriv n ≠ 0 := by have := hbdn.1; omega
  rw [← hrep (arithDeriv n) hdn0, ← hrep n hn0]
  exact hdec n hbn hbdn

/-- **Road C No-Go Theorem C.4 (`ω ≤ 3` Linear Obstruction):** Even restricted to reduced
transitions `n ↦ arithDeriv n` with `ω(n) ≤ 3` and `ω(arithDeriv n) ≤ 3`, there is **no**
completely additive function `Φ : ℕ → ℝ` (`Φ (a * b) = Φ a + Φ b` for `a, b ≠ 0`) that strictly
decreases at every step. Witnessed by 7 exact edges (`certLinearOmega3`, primes `≤ 13`). -/
theorem no_completely_additive_lyapunov_omega_le_three (Φ : ℕ → ℝ)
    (hadd : ∀ a b, a ≠ 0 → b ≠ 0 → Φ (a * b) = Φ a + Φ b) :
    ¬ ∀ n, inBox n → inBox (arithDeriv n) →
      n.primeFactors.card ≤ 3 → (arithDeriv n).primeFactors.card ≤ 3 →
      Φ (arithDeriv n) < Φ n := by
  intro hdec
  have hrep : ∀ n : ℕ, n ≠ 0 →
      Φ n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Φ p := by
    intro n hn
    have hpow : ∀ (p k : ℕ), p ≠ 0 → Φ (p ^ k) = (k : ℝ) * Φ p := by
      intro p k hp
      induction k with
      | zero =>
        have h1 : Φ 1 = Φ 1 + Φ 1 := by simpa using hadd 1 1 one_ne_zero one_ne_zero
        simp; linarith
      | succ k ih =>
        rw [pow_succ, hadd (p ^ k) p (pow_ne_zero k hp) hp, ih]
        push_cast; ring
    have hprod_add : ∀ (s : Finset ℕ) (g : ℕ → ℕ),
        (∀ x ∈ s, g x ≠ 0) → Φ (∏ x ∈ s, g x) = ∑ x ∈ s, Φ (g x) := by
      intro s g hg
      classical
      induction s using Finset.induction_on with
      | empty =>
        have h1 : Φ 1 = Φ 1 + Φ 1 := by simpa using hadd 1 1 one_ne_zero one_ne_zero
        simp; linarith
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          hadd _ _ (hg a (by simp)) (Finset.prod_ne_zero_iff.mpr fun x hx ↦ hg x (by simp [hx])),
          ih (fun x hx ↦ hg x (by simp [hx]))]
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have hrew : Φ n = Φ (∏ p ∈ n.primeFactors, p ^ n.factorization p) := congrArg Φ hfac.symm
    rw [hrew, hprod_add n.primeFactors (fun p ↦ p ^ n.factorization p)
      (fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    refine Finset.sum_congr rfl fun p hp ↦
      hpow p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hall_valid : ∀ entry ∈ NoGo.certLinearOmega3,
      0 < entry.1 ∧ NoGo.validEdge entry.2.1 entry.2.2 = true ∧
      entry.2.1.length ≤ 3 ∧ (NoGo.tgtPF entry.2.1 entry.2.2).length ≤ 3 := by
    intro entry hentry
    have hv := List.all_eq_true.mp NoGo.certLinearOmega3_valid entry hentry
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, hv.2⟩
  have hall_mem : ∀ entry ∈ NoGo.certLinearOmega3,
      (∀ pe ∈ entry.2.1, pe.1 ∈ [2, 3, 5, 7, 11, 13]) ∧
      (∀ pe ∈ NoGo.tgtPF entry.2.1 entry.2.2, pe.1 ∈ [2, 3, 5, 7, 11, 13]) := by
    intro entry hentry
    have hm := List.all_eq_true.mp NoGo.certLinearOmega3_primes_mem entry hentry
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    exact hm
  have hlt :
      (NoGo.certLinearOmega3.map fun entry ↦
        (entry.1 : ℝ) *
          ((NoGo.tgtPF entry.2.1 entry.2.2).map fun pe ↦ (pe.2 : ℝ) * Φ pe.1).sum).sum <
      (NoGo.certLinearOmega3.map fun entry ↦
        (entry.1 : ℝ) *
          (entry.2.1.map fun pe ↦ (pe.2 : ℝ) * Φ pe.1).sum).sum := by
    refine NoGo.list_map_sum_lt NoGo.certLinearOmega3 _ _ (by decide) fun entry hentry ↦ ?_
    obtain ⟨hm_pos, hedge, hlen_s, hlen_t⟩ := hall_valid entry hentry
    have hsrc_v : NoGo.validPF entry.2.1 = true := by
      simp only [NoGo.validEdge, Bool.and_eq_true] at hedge
      exact hedge.1.1.1
    obtain ⟨hderiv, htgt_v⟩ := NoGo.arithDeriv_evalPF_eq hedge
    have hbox_s : inBox (NoGo.evalPF entry.2.1) := NoGo.inBox_evalPF hsrc_v
    have hbox_t : inBox (arithDeriv (NoGo.evalPF entry.2.1)) :=
      hderiv ▸ NoGo.inBox_evalPF htgt_v
    have hcard_s : (NoGo.evalPF entry.2.1).primeFactors.card ≤ 3 := by
      rw [NoGo.primeFactors_card_evalPF hsrc_v]; exact hlen_s
    have hcard_t : (arithDeriv (NoGo.evalPF entry.2.1)).primeFactors.card ≤ 3 := by
      rw [hderiv, NoGo.primeFactors_card_evalPF htgt_v]; exact hlen_t
    have hlt_n := hdec (NoGo.evalPF entry.2.1) hbox_s hbox_t hcard_s hcard_t
    have hs0 : NoGo.evalPF entry.2.1 ≠ 0 := by have := hbox_s.1; omega
    have ht0 : arithDeriv (NoGo.evalPF entry.2.1) ≠ 0 := by have := hbox_t.1; omega
    rw [hrep (arithDeriv (NoGo.evalPF entry.2.1)) ht0, hrep (NoGo.evalPF entry.2.1) hs0,
      hderiv,
      NoGo.sum_primeFactors_evalPF htgt_v (fun p e ↦ (e : ℝ) * Φ p),
      NoGo.sum_primeFactors_evalPF hsrc_v (fun p e ↦ (e : ℝ) * Φ p)] at hlt_n
    exact mul_lt_mul_of_pos_left hlt_n (Nat.cast_pos.mpr hm_pos)
  have heq :
      (NoGo.certLinearOmega3.map fun entry ↦
        (entry.1 : ℝ) *
          ((NoGo.tgtPF entry.2.1 entry.2.2).map fun pe ↦ (pe.2 : ℝ) * Φ pe.1).sum).sum =
      (NoGo.certLinearOmega3.map fun entry ↦
        (entry.1 : ℝ) *
          (entry.2.1.map fun pe ↦ (pe.2 : ℝ) * Φ pe.1).sum).sum := by
    have hPnd : ([2, 3, 5, 7, 11, 13] : List ℕ).Nodup := by decide
    have htrue := NoGo.sum_weighted_linear_eq_pExpWeight NoGo.certLinearOmega3
      [2, 3, 5, 7, 11, 13] hPnd true
      (fun entry h ↦ (NoGo.arithDeriv_evalPF_eq (hall_valid entry h).2.1).2)
      (fun entry h ↦ (hall_mem entry h).2) Φ
    have hfalse := NoGo.sum_weighted_linear_eq_pExpWeight NoGo.certLinearOmega3
      [2, 3, 5, 7, 11, 13] hPnd false
      (fun entry h ↦ by
        have := (hall_valid entry h).2.1
        simp only [NoGo.validEdge, Bool.and_eq_true] at this
        exact this.1.1.1)
      (fun entry h ↦ (hall_mem entry h).1) Φ
    simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
    rw [htrue, hfalse]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    have hbal := List.all_eq_true.mp NoGo.certLinearOmega3_balanced p hp
    simp only [beq_iff_eq] at hbal
    rw [hbal]
  linarith

/-- **Road C No-Go Theorem C.5 (`ω ≤ 3` Prime-Additive Bank + `ω`-Correction Obstruction):**
Even restricted to reduced transitions `n ↦ arithDeriv n` with `ω(n) ≤ 3` and
`ω(arithDeriv n) ≤ 3`, there are **no** functions `w : ℕ → ℕ → ℝ` and `α : ℕ → ℝ` such that
`Φ(n) = α (ω(n)) + ∑ p ∈ n.primeFactors, w p (n.factorization p)` strictly decreases at every
step. Witnessed by 62 exact edges (`certBankOmega3`, primes `≤ 5347`). -/
theorem no_bank_omega_lyapunov_omega_le_three (w : ℕ → ℕ → ℝ) (α : ℕ → ℝ) :
    ¬ ∀ n, inBox n → inBox (arithDeriv n) →
      n.primeFactors.card ≤ 3 → (arithDeriv n).primeFactors.card ≤ 3 →
      (α (arithDeriv n).primeFactors.card +
        ∑ p ∈ (arithDeriv n).primeFactors, w p ((arithDeriv n).factorization p)) <
      (α n.primeFactors.card +
        ∑ p ∈ n.primeFactors, w p (n.factorization p)) := by
  intro hdec
  have hall_valid : ∀ entry ∈ NoGo.certBankOmega3,
      0 < entry.1 ∧ NoGo.validEdge entry.2.1 entry.2.2 = true ∧
      entry.2.1.length ≤ 3 ∧ (NoGo.tgtPF entry.2.1 entry.2.2).length ≤ 3 := by
    intro entry hentry
    have hv := List.all_eq_true.mp NoGo.certBankOmega3_valid entry hentry
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨hv.1.1.1, NoGo.validEdge_of_fastValidEdge hv.1.1.2, hv.1.2, hv.2⟩
  have hall_mem : ∀ entry ∈ NoGo.certBankOmega3,
      (∀ pe ∈ entry.2.1, pe ∈ NoGo.peListBankOmega3) ∧
      (∀ pe ∈ NoGo.tgtPF entry.2.1 entry.2.2, pe ∈ NoGo.peListBankOmega3) := by
    intro entry hentry
    have hm := List.all_eq_true.mp NoGo.certBankOmega3_mem_pe entry hentry
    simp only [Bool.and_eq_true, List.all_eq_true] at hm
    exact ⟨fun pe h ↦ (NoGo.memPE_iff _ _).mp (hm.1 pe h),
      fun pe h ↦ (NoGo.memPE_iff _ _).mp (hm.2 pe h)⟩
  have hlt :
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) *
          (α (NoGo.tgtPF entry.2.1 entry.2.2).length +
            ((NoGo.tgtPF entry.2.1 entry.2.2).map fun pe ↦ w pe.1 pe.2).sum)).sum <
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) *
          (α entry.2.1.length + (entry.2.1.map fun pe ↦ w pe.1 pe.2).sum)).sum := by
    refine NoGo.list_map_sum_lt NoGo.certBankOmega3 _ _ (by decide) fun entry hentry ↦ ?_
    obtain ⟨hm_pos, hedge, hlen_s, hlen_t⟩ := hall_valid entry hentry
    have hsrc_v : NoGo.validPF entry.2.1 = true := by
      simp only [NoGo.validEdge, Bool.and_eq_true] at hedge
      exact hedge.1.1.1
    obtain ⟨hderiv, htgt_v⟩ := NoGo.arithDeriv_evalPF_eq hedge
    have hbox_s : inBox (NoGo.evalPF entry.2.1) := NoGo.inBox_evalPF hsrc_v
    have hbox_t : inBox (arithDeriv (NoGo.evalPF entry.2.1)) :=
      hderiv ▸ NoGo.inBox_evalPF htgt_v
    have hcard_s : (NoGo.evalPF entry.2.1).primeFactors.card ≤ 3 := by
      rw [NoGo.primeFactors_card_evalPF hsrc_v]; exact hlen_s
    have hcard_t : (arithDeriv (NoGo.evalPF entry.2.1)).primeFactors.card ≤ 3 := by
      rw [hderiv, NoGo.primeFactors_card_evalPF htgt_v]; exact hlen_t
    have hlt_n := hdec (NoGo.evalPF entry.2.1) hbox_s hbox_t hcard_s hcard_t
    rw [hderiv, NoGo.primeFactors_card_evalPF htgt_v, NoGo.primeFactors_card_evalPF hsrc_v,
      NoGo.sum_primeFactors_evalPF htgt_v, NoGo.sum_primeFactors_evalPF hsrc_v] at hlt_n
    exact mul_lt_mul_of_pos_left hlt_n (Nat.cast_pos.mpr hm_pos)
  have hsplit_tgt :
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) *
          (α (NoGo.tgtPF entry.2.1 entry.2.2).length +
            ((NoGo.tgtPF entry.2.1 entry.2.2).map fun pe ↦ w pe.1 pe.2).sum)).sum =
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) * α (NoGo.tgtPF entry.2.1 entry.2.2).length).sum +
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) * ((NoGo.tgtPF entry.2.1 entry.2.2).map fun pe ↦ w pe.1 pe.2).sum).sum := by
    simp_rw [mul_add]
    exact NoGo.list_map_sum_add NoGo.certBankOmega3 _ _
  have hsplit_src :
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) *
          (α entry.2.1.length + (entry.2.1.map fun pe ↦ w pe.1 pe.2).sum)).sum =
      (NoGo.certBankOmega3.map fun entry ↦ (entry.1 : ℝ) * α entry.2.1.length).sum +
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) * (entry.2.1.map fun pe ↦ w pe.1 pe.2).sum).sum := by
    simp_rw [mul_add]
    exact NoGo.list_map_sum_add NoGo.certBankOmega3 _ _
  have hpe_eq :
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) * ((NoGo.tgtPF entry.2.1 entry.2.2).map fun pe ↦ w pe.1 pe.2).sum).sum =
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) * (entry.2.1.map fun pe ↦ w pe.1 pe.2).sum).sum := by
    have htrue := NoGo.sum_weighted_evalPF_eq_peWeight_over NoGo.certBankOmega3
      NoGo.peListBankOmega3 NoGo.peListBankOmega3_nodup true
      (fun entry h ↦ (NoGo.arithDeriv_evalPF_eq (hall_valid entry h).2.1).2)
      (fun entry h ↦ (hall_mem entry h).2) w
    have hfalse := NoGo.sum_weighted_evalPF_eq_peWeight_over NoGo.certBankOmega3
      NoGo.peListBankOmega3 NoGo.peListBankOmega3_nodup false
      (fun entry h ↦ by
        have := (hall_valid entry h).2.1
        simp only [NoGo.validEdge, Bool.and_eq_true] at this
        exact this.1.1.1)
      (fun entry h ↦ (hall_mem entry h).1) w
    simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
    rw [htrue, hfalse]
    refine congrArg List.sum (List.map_congr_left fun pe hpe ↦ ?_)
    have hbal := List.all_eq_true.mp NoGo.certBankOmega3_pe_balanced pe hpe
    simp only [beq_iff_eq, NoGo.peWeightB_eq_peWeight] at hbal
    rw [hbal]
  have hom_eq :
      (NoGo.certBankOmega3.map fun entry ↦
        (entry.1 : ℝ) * α (NoGo.tgtPF entry.2.1 entry.2.2).length).sum =
      (NoGo.certBankOmega3.map fun entry ↦ (entry.1 : ℝ) * α entry.2.1.length).sum := by
    have htrue := NoGo.sum_weighted_omega_eq_omegaWeight NoGo.certBankOmega3 true
      (fun entry h ↦ by
        have hv := (NoGo.arithDeriv_evalPF_eq (hall_valid entry h).2.1).2
        have hne := NoGo.validPF_ne_nil hv
        exact ⟨Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne).ne', (hall_valid entry h).2.2.2⟩) α
    have hfalse := NoGo.sum_weighted_omega_eq_omegaWeight NoGo.certBankOmega3 false
      (fun entry h ↦ by
        have hv : NoGo.validPF entry.2.1 = true := by
          have := (hall_valid entry h).2.1
          simp only [NoGo.validEdge, Bool.and_eq_true] at this
          exact this.1.1.1
        have hne := NoGo.validPF_ne_nil hv
        exact ⟨Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne).ne', (hall_valid entry h).2.2.1⟩) α
    simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
    rw [htrue, hfalse]
    refine congrArg List.sum (List.map_congr_left fun k hk ↦ ?_)
    have hbal := List.all_eq_true.mp NoGo.certBankOmega3_omega_balanced k hk
    simp only [beq_iff_eq] at hbal
    rw [hbal]
  linarith

/-- Corollary of Theorem C.5: setting `α = 0`, no pure prime-additive bank potential
`∑ p ∈ n.primeFactors, w p (n.factorization p)` strictly decreases on reduced `ω ≤ 3` steps. -/
theorem no_prime_additive_lyapunov_omega_le_three (w : ℕ → ℕ → ℝ) :
    ¬ ∀ n, inBox n → inBox (arithDeriv n) →
      n.primeFactors.card ≤ 3 → (arithDeriv n).primeFactors.card ≤ 3 →
      (∑ p ∈ (arithDeriv n).primeFactors, w p ((arithDeriv n).factorization p)) <
        (∑ p ∈ n.primeFactors, w p (n.factorization p)) := by
  intro hdec
  apply no_bank_omega_lyapunov_omega_le_three w (fun _ ↦ 0)
  intro n hbn hbdn hcn hcdn
  simpa using hdec n hbn hbdn hcn hcdn

end LeanLab.A003415
