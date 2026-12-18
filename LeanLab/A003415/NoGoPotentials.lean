import LeanLab.A003415.Valuations

/-!
# Road C: Exact No-Go Theorems for Stepwise Additive-by-Prime Potentials

We formalize the two exact Farkas No-Go certificates from `scripts/potential_lp.py`:

* **No-Go Theorem C.1 (`no_completely_additive_lyapunov`):** There is no completely additive
  function `Φ : ℕ → ℝ` satisfying `Φ (arithDeriv n) < Φ n` for all `n ∈ inBox` with
  `arithDeriv n ∈ inBox`. Witnessed by 9 exact edges (`certLinear19`, total multiplicity `200`,
  primes `≤ 19`) balancing every prime exponent, and also by the stronger 25-edge certificate.
* **No-Go Theorem C.3 (`no_prime_additive_lyapunov`):** There is no function
  `w : ℕ → ℕ → ℝ` such that `Φ_w(n) = ∑ p ∈ n.primeFactors, w p (n.factorization p)` satisfies
  `Φ_w (arithDeriv n) < Φ_w n` for all `n ∈ inBox` with `arithDeriv n ∈ inBox`. Witnessed by
  25 exact edges (`certBank23`, total multiplicity `255276`, primes `≤ 23`) balancing every
  prime power `(p, e)`.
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

end LeanLab.A003415
