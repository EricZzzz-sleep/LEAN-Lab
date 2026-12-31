import Mathlib

/-!
# MATH 146 — Linear Algebra 1

Lean 4 formalization of the theorem statements from Chapters 1–8 (and Appendices A1–A8) of
*Math 146 Notes - Linear Algebra* by Laurent W. Marcoux (University of Waterloo, April 8, 2024).

Conventions:
* Definitions from the notes are given as `def`s when Mathlib's version differs
  from the course's, otherwise Mathlib's notion is used directly.
* Each theorem is named by a short form of its formal name, and its docstring starts with that
  name in bold.
-/

open scoped Matrix Polynomial

noncomputable section

namespace MATH146

/-! ## Chapter 1: The Axiom of Choice, posets and Zorn's Lemma -/

/-- The Axiom of Choice: every family of nonempty sets indexed by a nonempty index set has a
nonempty Cartesian product. -/
def AxiomOfChoice.{u} : Prop :=
  ∀ {Λ U : Type u} (X : Λ → Set U),
    Nonempty Λ → (∀ l, (X l).Nonempty) → Nonempty (∀ l, X l)

/-- Zorn's Lemma: if `(Y, ≤)` is a poset in which every chain has an upper bound, then `Y` has a
maximal element. -/
def ZornsLemma.{u} : Prop :=
  ∀ (Y : Type u) (_ : PartialOrder Y),
    (∀ C : Set Y, IsChain (· ≤ ·) C → ∃ u : Y, ∀ c ∈ C, c ≤ u) →
    ∃ m : Y, ∀ y : Y, m ≤ y → y = m

/-- The Well-Ordering Principle: every nonempty set admits a partial order in which every nonempty
subset has a minimum element. -/
def WellOrderingPrinciple.{u} : Prop :=
  ∀ (Z : Type u), Nonempty Z →
    ∃ (_ : PartialOrder Z), ∀ S : Set Z, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, m ≤ x

/-- **Equivalence of the Axiom of Choice, Zorn's Lemma and the Well-Ordering Principle**: the Axiom
of Choice, Zorn's Lemma, and the Well-Ordering Principle are mutually equivalent. -/
theorem ac_zorn_wellOrdering_tfae.{u} :
    List.TFAE [AxiomOfChoice.{u}, ZornsLemma.{u}, WellOrderingPrinciple.{u}] := by
  have hAC : AxiomOfChoice.{u} :=
    fun _ _ hX ↦ ⟨fun l ↦ ⟨(hX l).choose, (hX l).choose_spec⟩⟩
  have hZL : ZornsLemma.{u} := fun Y _ hC ↦ by
    obtain ⟨m, hm⟩ := zorn_le hC
    exact ⟨m, fun y hy ↦ (hm.eq_of_le hy).symm⟩
  have hWO : WellOrderingPrinciple.{u} := fun Z _ ↦ by
    let r : Z → Z → Prop := WellOrderingRel
    have : IsWellOrder Z r := inferInstance
    let po : PartialOrder Z :=
      { le := fun a b ↦ r a b ∨ a = b
        le_refl := fun _ ↦ Or.inr rfl
        le_trans := fun a b c hab hbc ↦ by
          rcases hab with hab | rfl
          · rcases hbc with hbc | rfl
            · exact Or.inl (IsTrans.trans a b c hab hbc)
            · exact Or.inl hab
          · exact hbc
        le_antisymm := fun a b hab hba ↦ by
          rcases hab with hab | rfl
          · rcases hba with hba | rfl
            · exact (asymm hab hba).elim
            · rfl
          · rfl }
    refine ⟨po, fun S hS ↦ ?_⟩
    obtain ⟨m, hmS, hmin⟩ := ((isWellFounded_iff Z r).mp inferInstance).has_min S hS
    refine ⟨m, hmS, fun x hx ↦ ?_⟩
    rcases trichotomous_of r m x with h | rfl | h
    · exact Or.inl h
    · exact Or.inr rfl
    · exact (hmin x hx h).elim
  tfae_have 1 → 2 := fun _ ↦ hZL
  tfae_have 2 → 3 := fun _ ↦ hWO
  tfae_have 3 → 1 := fun _ ↦ hAC
  tfae_finish

/-- **Axiom of Choice, choice function form**: the Axiom of Choice is equivalent to the existence of
a choice function on the collection of nonempty subsets of any nonempty set. -/
theorem ac_iff_choice_function.{u} :
    AxiomOfChoice.{u} ↔
      ∀ (X : Type u), Nonempty X →
        ∃ g : {Y : Set X // Y.Nonempty} → X, ∀ Y, g Y ∈ Y.1 := by
  constructor
  · intro hAC X hX
    have hidx : Nonempty {Y : Set X // Y.Nonempty} := ⟨⟨Set.univ, ⟨hX.some, trivial⟩⟩⟩
    obtain ⟨f⟩ := hAC (fun Y : {Y : Set X // Y.Nonempty} ↦ Y.1) hidx (fun Y ↦ Y.2)
    exact ⟨fun Y ↦ (f Y).1, fun Y ↦ (f Y).2⟩
  · intro hCF Λ U X hΛ hX
    obtain ⟨u, _⟩ := hX hΛ.some
    obtain ⟨g, hg⟩ := hCF U ⟨u⟩
    exact ⟨fun l ↦ ⟨g ⟨X l, hX l⟩, hg ⟨X l, hX l⟩⟩⟩

/-! ## Chapter 2: Vector spaces and subspaces -/

section Chapter2

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A subset `W` of a vector space `V` over `F` is a subspace if it is the carrier of a `Submodule F
V`. -/
def IsSubspace (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (W : Set V) : Prop :=
  ∃ S : Submodule F V, (S : Set V) = W

/-- The coset `v + W = {v + w | w ∈ W}` of a subspace `W`. -/
def coset (v : V) (W : Submodule F V) : Set V :=
  {x : V | ∃ w ∈ W, x = v + w}

/-- **Cancellation**: if `x + y = x + z` in a vector space, then `y = z`. -/
theorem vector_cancellation {x y z : V} (h : x + y = x + z) : y = z :=
  add_left_cancel h

/-- **Uniqueness of the zero vector**: the zero vector of a vector space is unique. -/
theorem zero_unique {z : V} (hz : ∀ x : V, x + z = x) : z = 0 := by
  simpa using hz 0

/-- **Uniqueness of additive inverses**: the additive inverse of a vector is unique. -/
theorem neg_unique {x y : V} (h : x + y = 0) : y = -x :=
  eq_neg_of_add_eq_zero_right h

/-- **Scalar multiplication by zero**: `0 • x = 0` for all `x ∈ V`. -/
theorem zero_smul_vs (x : V) : (0 : F) • x = 0 :=
  zero_smul F x

/-- **Negation of the scalar**: `(-κ) • x = -(κ • x)` for all `κ ∈ F` and `x ∈ V`. -/
theorem neg_smul_vs (κ : F) (x : V) : (-κ) • x = -(κ • x) :=
  neg_smul κ x

/-- **Scalar multiple of the zero vector**: `κ • 0 = 0` for all `κ ∈ F`. -/
theorem smul_zero_vs (κ : F) : κ • (0 : V) = 0 :=
  smul_zero κ

/-- **Negation of a scalar multiple**: `-(κ • x) = κ • (-x)` for all `κ ∈ F` and
`x ∈ V`. -/
theorem smul_neg_vs (κ : F) (x : V) : -(κ • x) = κ • (-x) :=
  (smul_neg κ x).symm

/-- **Subspace Test**: equivalent characterizations of a subspace `W ⊆ V`. -/
theorem subspace_test (W : Set V) :
    List.TFAE
      [ IsSubspace F W,
        W.Nonempty ∧
          ∀ (κ : F), ∀ w₁ ∈ W, ∀ w₂ ∈ W, κ • w₁ ∈ W ∧ w₁ + w₂ ∈ W,
        W.Nonempty ∧
          ∀ (κ : F), ∀ w₁ ∈ W, ∀ w₂ ∈ W, κ • w₁ + w₂ ∈ W ] := by
  tfae_have 1 → 2 := by
    rintro ⟨S, rfl⟩
    exact ⟨⟨0, S.zero_mem⟩,
      fun κ w₁ hw₁ w₂ hw₂ ↦ ⟨S.smul_mem κ hw₁, S.add_mem hw₁ hw₂⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨hne, h⟩
    refine ⟨hne, fun κ w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    exact (h 1 (κ • w₁) (h κ w₁ hw₁ w₂ hw₂).1 w₂ hw₂).2
  tfae_have 3 → 1 := by
    rintro ⟨⟨w₀, hw₀⟩, h⟩
    have h0 : (0 : V) ∈ W := by
      have := h (-1) w₀ hw₀ w₀ hw₀
      simpa using this
    refine ⟨{
      carrier := W
      zero_mem' := h0
      add_mem' := fun {a b} ha hb ↦ by
        have := h 1 a ha b hb
        simpa using this
      smul_mem' := fun κ {a} ha ↦ by
        have := h κ a ha 0 h0
        simpa using this
    }, rfl⟩
  tfae_finish

/-- **Intersection of subspaces**: an arbitrary intersection of subspaces of `V` is a subspace of
`V`. -/
theorem iInter_subspace {Λ : Type*} (W : Λ → Submodule F V) :
    IsSubspace F (⋂ l, (W l : Set V)) :=
  ⟨⨅ l, W l, by simp⟩

/-- **Criterion for a coset to be a subspace**: a coset `v + W` is a subspace of `V` if and only if
`v ∈ W`. -/
theorem coset_isSubspace_iff (v : V) (W : Submodule F V) :
    IsSubspace F (coset v W) ↔ v ∈ W := by
  constructor
  · rintro ⟨S, hS⟩
    have h0 : (0 : V) ∈ coset v W := hS ▸ S.zero_mem
    rcases h0 with ⟨w, hw, hvw⟩
    have hv : v = -w := eq_neg_of_add_eq_zero_left hvw.symm
    exact hv ▸ W.neg_mem hw
  · intro hv
    refine ⟨W, ?_⟩
    ext x
    constructor
    · intro hx
      exact ⟨x - v, W.sub_mem hx hv, by abel⟩
    · rintro ⟨w, hw, rfl⟩
      exact W.add_mem hv hw

/-- **Equality of cosets**: `x + W = y + W` if and only if `x - y ∈ W`. -/
theorem coset_eq_iff (x y : V) (W : Submodule F V) :
    coset x W = coset y W ↔ x - y ∈ W := by
  constructor
  · intro h
    have hx : x ∈ coset x W := ⟨0, W.zero_mem, by simp⟩
    rw [h] at hx
    rcases hx with ⟨w, hw, rfl⟩
    simpa using hw
  · intro hxy
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(x - y) + w, W.add_mem hxy hw, by abel⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨-(x - y) + w, W.add_mem (W.neg_mem hxy) hw, by abel⟩

/-- **Coset operations are well-defined**: coset addition and scalar multiplication are
well-defined. -/
theorem coset_add_smul_wellDefined {W : Submodule F V} {x₁ x₂ y₁ y₂ : V} (κ : F)
    (hx : coset x₁ W = coset x₂ W) (hy : coset y₁ W = coset y₂ W) :
    coset (x₁ + y₁) W = coset (x₂ + y₂) W ∧
    coset (κ • x₁) W = coset (κ • x₂) W := by
  rw [coset_eq_iff] at hx hy ⊢
  rw [coset_eq_iff]
  constructor
  · have h : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by abel
    rw [h]
    exact W.add_mem hx hy
  · rw [← smul_sub]
    exact W.smul_mem κ hx

/-- **Quotient space**: the quotient `V ⧸ W` is a vector space over `F` whose operations agree
with coset addition and scalar multiplication via the quotient map. -/
theorem quotient_mkQ_coset_compat (W : Submodule F V) (κ : F) (x y : V) :
    Submodule.mkQ W (x + y) = Submodule.mkQ W x + Submodule.mkQ W y ∧
    Submodule.mkQ W (κ • x) = κ • Submodule.mkQ W x ∧
    (Submodule.mkQ W x = Submodule.mkQ W y ↔ coset x W = coset y W) := by
  refine ⟨map_add _ _ _, map_smul _ _ _, ?_⟩
  rw [coset_eq_iff, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

end Chapter2

/-! ## Chapter 3: Linear spans and linear independence -/

section Chapter3

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A subset `S ⊆ V` is linearly independent over `F`. -/
def IsLinIndep (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Set V) : Prop :=
  LinearIndependent F ((↑) : S → V)

/-- **Span is the smallest subspace**: `span S` is the smallest subspace of `V` containing `S`. -/
theorem span_smallest_subspace (S : Set V) :
    S ⊆ (Submodule.span F S : Set V) ∧
    ∀ W : Submodule F V, S ⊆ (W : Set V) → Submodule.span F S ≤ W :=
  ⟨Submodule.subset_span, fun _ hW ↦ Submodule.span_le.mpr hW⟩

/-- **Linear dependence of an extended set**: if `S` is linearly independent and `x ∉ S`, then
`insert x S` is linearly dependent if and only if `x ∈ span S`. -/
theorem not_linIndep_insert_iff_mem_span {S : Set V} {x : V}
    (hS : IsLinIndep F S) (hx : x ∉ S) :
    ¬ IsLinIndep F (insert x S) ↔ x ∈ Submodule.span F S := by
  constructor
  · intro h
    by_contra hxspan
    exact h (LinearIndepOn.id_insert hS hxspan)
  · intro hxspan hli
    have hmem : x ∈ LinearMap.range (Finsupp.linearCombination F ((↑) : S → V)) := by
      rwa [Finsupp.range_linearCombination, Subtype.range_coe]
    obtain ⟨c, hc⟩ := hmem
    let inc : S → ↥(insert x S) := Set.inclusion (Set.subset_insert x S)
    let d : ↥(insert x S) →₀ F :=
      Finsupp.mapDomain inc c - Finsupp.single ⟨x, Set.mem_insert x S⟩ 1
    have hd0 : Finsupp.linearCombination F ((↑) : ↥(insert x S) → V) d = 0 := by
      simp only [d, map_sub, Finsupp.linearCombination_mapDomain,
        Finsupp.linearCombination_single, one_smul]
      have hcomp : ((↑) : ↥(insert x S) → V) ∘ inc = ((↑) : S → V) := rfl
      rw [hcomp, hc, sub_self]
    have hd : d = 0 := hli (hd0.trans (map_zero _).symm)
    have hval := congrArg (fun f : ↥(insert x S) →₀ F ↦ f ⟨x, Set.mem_insert x S⟩) hd
    have hmap0 : Finsupp.mapDomain inc c ⟨x, Set.mem_insert x S⟩ = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨⟨y, hyS⟩, hyx⟩
      have hEq : y = x := Subtype.ext_iff.mp hyx
      exact hx (hEq ▸ hyS)
    simp [d, hmap0] at hval

end Chapter3

/-! ## Chapter 4: Bases and dimension -/

section Chapter4

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A (Hamel) basis of `V` is a maximal linearly independent subset of `V`. -/
def IsHamelBasis (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (B : Set V) : Prop :=
  IsLinIndep F B ∧ ∀ D : Set V, B ⊆ D → IsLinIndep F D → D = B

/-- **Basis = linearly independent spanning set**: `B` is a basis of `V` if and only if `B` is
linearly independent and spans `V`. -/
theorem isHamelBasis_iff_linIndep_and_span (B : Set V) :
    IsHamelBasis F B ↔ IsLinIndep F B ∧ Submodule.span F B = ⊤ := by
  constructor
  · rintro ⟨hli, hmax⟩
    refine ⟨hli, eq_top_iff.mpr fun x _ ↦ ?_⟩
    by_contra hx
    have hxB : x ∉ B := fun h ↦ hx (Submodule.subset_span h)
    have hli' : IsLinIndep F (insert x B) := LinearIndepOn.id_insert hli hx
    have heq := hmax (insert x B) (Set.subset_insert x B) hli'
    exact hxB (heq ▸ Set.mem_insert x B)
  · rintro ⟨hli, hspan⟩
    refine ⟨hli, fun D hBD hD ↦ Set.Subset.antisymm (fun x hxD ↦ ?_) hBD⟩
    by_contra hxB
    have hsub : insert x B ⊆ D := Set.insert_subset hxD hBD
    have hli' : IsLinIndep F (insert x B) :=
      hD.comp (Set.inclusion hsub) (Set.inclusion_injective hsub)
    have hxspan : x ∈ Submodule.span F B := hspan ▸ Submodule.mem_top
    exact (not_linIndep_insert_iff_mem_span hli hxB).mpr hxspan hli'

/-- **Unique representation in a basis**: `B` is a basis of `V` if and only if every vector in `V`
can be written uniquely as a finite linear combination of elements of `B`. -/
theorem isHamelBasis_iff_unique_linearCombination (B : Set V) :
    IsHamelBasis F B ↔
      ∀ x : V, ∃! c : B →₀ F, Finsupp.linearCombination F ((↑) : B → V) c = x := by
  rw [isHamelBasis_iff_linIndep_and_span, ← Function.bijective_iff_existsUnique,
    Function.Bijective]
  have h1 : IsLinIndep F B ↔
      Function.Injective (Finsupp.linearCombination F ((↑) : B → V)) := Iff.rfl
  have h2 : Submodule.span F B = ⊤ ↔
      Function.Surjective (Finsupp.linearCombination F ((↑) : B → V)) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe]
  exact and_congr h1 h2

/-- **Spanning sets contain a basis**: every finite spanning set of `V` contains a basis of `V`. -/
theorem exists_subset_basis_of_finset_span {S : Finset V}
    (hS : Submodule.span F (S : Set V) = ⊤) :
    ∃ B : Finset V, B ⊆ S ∧ IsHamelBasis F (B : Set V) := by
  obtain ⟨B, hBS, hspan, hli⟩ := exists_linearIndependent F (S : Set V)
  have hBfin : B.Finite := S.finite_toSet.subset hBS
  refine ⟨hBfin.toFinset, ?_, ?_⟩
  · intro x hx
    exact hBS (hBfin.mem_toFinset.mp hx)
  · rw [Set.Finite.coe_toFinset, isHamelBasis_iff_linIndep_and_span]
    exact ⟨hli, hspan.trans hS⟩

/-- **Equality of spans**: if `T ⊆ span S` and `S ⊆ span T`, then `span S = span T`. -/
theorem span_eq_of_subset_span {S T : Set V}
    (hTS : T ⊆ (Submodule.span F S : Set V)) (hST : S ⊆ (Submodule.span F T : Set V)) :
    Submodule.span F S = Submodule.span F T :=
  le_antisymm (Submodule.span_le.mpr hST) (Submodule.span_le.mpr hTS)

/-- **Exchange Lemma**: exchange property for spans. -/
theorem exchange_span {S₀ : Set V} {s y : V}
    (hy : y ∈ Submodule.span F (insert s S₀)) (hy0 : y ∉ Submodule.span F S₀) :
    s ∈ Submodule.span F (insert y S₀) ∧
    Submodule.span F (insert s S₀) = Submodule.span F (insert y S₀) := by
  rcases Submodule.mem_span_insert.mp hy with ⟨a, z, hz, rfl⟩
  have ha : a ≠ 0 := by
    rintro rfl
    simp [hz] at hy0
  have hs : s ∈ Submodule.span F (insert (a • s + z) S₀) := by
    rw [Submodule.mem_span_insert]
    refine ⟨a⁻¹, -(a⁻¹ • z), Submodule.neg_mem _ (Submodule.smul_mem _ _ hz), ?_⟩
    rw [smul_add, inv_smul_smul₀ ha, add_neg_cancel_right]
  refine ⟨hs, span_eq_of_subset_span ?_ ?_⟩
  · exact Set.insert_subset hy (Set.Subset.trans (Set.subset_insert s S₀) Submodule.subset_span)
  · exact Set.insert_subset hs (Set.Subset.trans (Set.subset_insert _ S₀) Submodule.subset_span)

/-- **Exchange Lemma with an additional set**: exchange property with an additional subset `C`. -/
theorem exchange_span_union {S₀ C : Set V} {s y : V}
    (hy : y ∈ Submodule.span F (insert s S₀)) (hy0 : y ∉ Submodule.span F S₀) :
    Submodule.span F (insert s S₀ ∪ C) = Submodule.span F (insert y S₀ ∪ C) := by
  rw [Submodule.span_union, Submodule.span_union, (exchange_span hy hy0).2]

/-- **Steinitz's Replacement Theorem**: a linearly independent set `L` inside the span of a finite
set `S` has `|L| ≤ |S|` and can replace `|L|` elements of `S` while preserving the span. -/
theorem steinitz_replacement {S L : Finset V}
    (hL : IsLinIndep F (L : Set V))
    (hLS : (L : Set V) ⊆ (Submodule.span F (S : Set V) : Set V)) :
    L.card ≤ S.card ∧
    ∃ H : Finset V, H ⊆ S ∧ H.card = S.card - L.card ∧
      Submodule.span F (S : Set V) = Submodule.span F ((L : Set V) ∪ (H : Set V)) := by
  classical
  let W : Submodule F V := Submodule.span F (S : Set V)
  have : FiniteDimensional F W := FiniteDimensional.span_of_finite F S.finite_toSet
  obtain ⟨B, hBsub, hLB, hBspan, hBli⟩ :=
    exists_linearIndepOn_id_extension hL (Set.subset_union_left (t := (S : Set V)))
  have hBfin : B.Finite := (L.finite_toSet.union S.finite_toSet).subset hBsub
  let Bfin : Finset V := hBfin.toFinset
  have hBcoe : (Bfin : Set V) = B := hBfin.coe_toFinset
  have hLBfin : L ⊆ Bfin := fun x hx ↦ hBfin.mem_toFinset.mpr (hLB hx)
  let H₀ : Finset V := Bfin \ L
  have hH₀S : H₀ ⊆ S := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxL⟩
    rcases hBsub (hBfin.mem_toFinset.mp hxB) with h | h
    · exact (hxL h).elim
    · exact h
  have hBspanW : Submodule.span F B = W := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.subset_union_right.trans hBspan))
    exact Submodule.span_le.mpr (hBsub.trans (Set.union_subset hLS Submodule.subset_span))
  have hBcard : Bfin.card ≤ S.card := by
    have hliW : LinearIndependent F (fun x : Bfin ↦ (⟨x.1, hBspanW ▸ Submodule.subset_span
        (hBcoe ▸ x.2)⟩ : W)) := by
      have hBli' : LinearIndependent F ((↑) : B → V) := hBli
      have h1 : LinearIndependent F ((↑) : Bfin → V) :=
        hBli'.comp (fun x : Bfin ↦ ⟨x.1, hBcoe ▸ x.2⟩)
          (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → V) h))
      exact h1.of_comp W.subtype
    have hle1 : Bfin.card ≤ Module.finrank F W := by
      simpa using hliW.fintype_card_le_finrank
    have hle2 : Module.finrank F W ≤ S.card := by
      simpa [W] using finrank_span_le_card (R := F) (S : Set V)
    exact hle1.trans hle2
  have hLleS : L.card ≤ S.card := (Finset.card_le_card hLBfin).trans hBcard
  have hH₀card : H₀.card ≤ S.card - L.card := by
    have h1 : H₀.card = Bfin.card - L.card := Finset.card_sdiff_of_subset hLBfin
    omega
  have hsdiff_card : S.card - L.card - H₀.card ≤ (S \ H₀).card := by
    rw [Finset.card_sdiff_of_subset hH₀S]
    omega
  obtain ⟨K, hKS, hKcard⟩ := Finset.exists_subset_card_eq hsdiff_card
  let H : Finset V := H₀ ∪ K
  have hH₀H : H₀ ⊆ H := Finset.subset_union_left
  have hHS : H ⊆ S := Finset.union_subset hH₀S (hKS.trans Finset.sdiff_subset)
  have hdisj : Disjoint H₀ K :=
    Finset.disjoint_left.mpr fun x hxH₀ hxK ↦ (Finset.mem_sdiff.mp (hKS hxK)).2 hxH₀
  have hHcard : H.card = S.card - L.card := by
    rw [Finset.card_union_of_disjoint hdisj, hKcard]
    omega
  refine ⟨hLleS, H, hHS, hHcard, le_antisymm ?_ ?_⟩
  · change W ≤ Submodule.span F ((L : Set V) ∪ (H : Set V))
    rw [← hBspanW, ← hBcoe]
    apply Submodule.span_mono
    intro x hx
    by_cases hxL : x ∈ L
    · exact Or.inl hxL
    · exact Or.inr (hH₀H (Finset.mem_sdiff.mpr ⟨hx, hxL⟩))
  · exact Submodule.span_le.mpr
      (Set.union_subset hLS (fun x hx ↦ Submodule.subset_span (hHS hx)))

/-- **Invariance of dimension**: if `V` has a finite basis of cardinality `d`, then every basis of
`V` is finite and has the same cardinality `d`. -/
theorem basis_card_eq {B : Finset V} {D : Set V}
    (hB : IsHamelBasis F (B : Set V)) (hD : IsHamelBasis F D) :
    ∃ D' : Finset V, (D' : Set V) = D ∧ D'.card = B.card := by
  rw [isHamelBasis_iff_linIndep_and_span] at hB hD
  let bB : Module.Basis (B : Set V) F V := Module.Basis.mk hB.1 (by simpa using hB.2.ge)
  let bD : Module.Basis D F V := Module.Basis.mk hD.1 (by simpa using hD.2.ge)
  have : FiniteDimensional F V := Module.Finite.of_basis bB
  have : Finite D := Module.Finite.finite_basis bD
  have hDfin : D.Finite := Set.toFinite D
  refine ⟨hDfin.toFinset, hDfin.coe_toFinset, ?_⟩
  have h1 : Module.finrank F V = B.card := by
    rw [Module.finrank_eq_card_basis bB]
    simp
  have h2 : Module.finrank F V = hDfin.toFinset.card := by
    let _ : Fintype D := Fintype.ofFinite D
    rw [Module.finrank_eq_card_basis bD, ← Set.toFinset_card D]
    simp
  omega

/-- **Size of spanning sets**: in a finite-dimensional space `V`, every finite spanning set has size
at least `dim V`, and one of size `dim V` is a basis. -/
theorem finset_span_card_ge_finrank [FiniteDimensional F V] {S : Finset V}
    (hS : Submodule.span F (S : Set V) = ⊤) :
    Module.finrank F V ≤ S.card ∧
    (S.card = Module.finrank F V → IsHamelBasis F (S : Set V)) := by
  have hle : Module.finrank F V ≤ S.card := by
    have h1 := finrank_span_le_card (R := F) (S : Set V)
    rw [hS, finrank_top] at h1
    simpa using h1
  refine ⟨hle, fun hcard ↦ ?_⟩
  rw [isHamelBasis_iff_linIndep_and_span]
  refine ⟨?_, hS⟩
  have h1 : LinearIndependent F ((↑) : ↥(S : Set V) → V) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank
      (by simpa [Subtype.range_coe] using hS.ge)
      (by simpa using hcard)
  exact h1

/-- **Size of linearly independent sets**: in a finite-dimensional space `V`, every linearly
independent set is finite with at most `dim V` elements, and one with `dim V` elements is a
basis. -/
theorem linIndep_finite_and_ncard_le_finrank [FiniteDimensional F V] {L : Set V}
    (hL : IsLinIndep F L) :
    L.Finite ∧ L.ncard ≤ Module.finrank F V ∧
    (L.ncard = Module.finrank F V → IsHamelBasis F L) := by
  have : Finite L := hL.finite
  have hLfin : L.Finite := Set.toFinite L
  let _ : Fintype L := Fintype.ofFinite L
  have hncard : L.ncard = Fintype.card L := by
    rw [Set.ncard_eq_toFinset_card L hLfin, ← Set.toFinset_card L]
    simp
  have hle : L.ncard ≤ Module.finrank F V := by
    rw [hncard]
    exact hL.fintype_card_le_finrank
  refine ⟨hLfin, hle, fun hcard ↦ ?_⟩
  rw [isHamelBasis_iff_linIndep_and_span]
  refine ⟨hL, ?_⟩
  have htop := hL.span_eq_top_of_card_eq_finrank' (hncard ▸ hcard)
  simpa using htop

/-- **Extension to a basis**: in a finite-dimensional space `V`, every linearly independent subset
can be extended to a basis of `V`. -/
theorem linIndep_extend_to_basis [FiniteDimensional F V] {L : Set V}
    (hL : IsLinIndep F L) :
    ∃ B : Set V, L ⊆ B ∧ IsHamelBasis F B := by
  obtain ⟨B, -, hLB, hspan, hli⟩ := exists_linearIndepOn_id_extension hL (Set.subset_univ L)
  refine ⟨B, hLB, (isHamelBasis_iff_linIndep_and_span B).mpr ⟨hli, ?_⟩⟩
  exact eq_top_iff.mpr fun x _ ↦ hspan trivial

/-- **Dimension of a subspace**: every subspace `W` of a finite-dimensional space `V` is
finite-dimensional with `dim W ≤ dim V`, and equality forces `W = V`. -/
theorem subspace_finrank_le [FiniteDimensional F V] (W : Submodule F V) :
    FiniteDimensional F W ∧
    Module.finrank F W ≤ Module.finrank F V ∧
    (Module.finrank F W = Module.finrank F V → W = ⊤) :=
  ⟨inferInstance, Submodule.finrank_le W, Submodule.eq_top_of_finrank_eq⟩

/-- **Sum of finite-dimensional subspaces**: the sum of two finite-dimensional subspaces is
finite-dimensional. -/
theorem sup_finiteDimensional {Y Z : Submodule F V}
    [FiniteDimensional F Y] [FiniteDimensional F Z] :
    FiniteDimensional F ↥(Y ⊔ Z) :=
  inferInstance

/-- **Dimension formula for sums of subspaces**: `dim (Y + Z) + dim (Y ∩ Z) = dim Y + dim Z`. -/
theorem dimension_formula_sup_inf {Y Z : Submodule F V}
    [FiniteDimensional F Y] [FiniteDimensional F Z] :
    Module.finrank F ↥(Y ⊔ Z) + Module.finrank F ↥(Y ⊓ Z) =
      Module.finrank F Y + Module.finrank F Z :=
  Submodule.finrank_sup_add_finrank_inf_eq Y Z

/-- **Dimension criterion for direct sums**: if `Y + Z = V`, then `Y ∩ Z = {0}` if and only if
`dim V = dim Y + dim Z`. -/
theorem inf_eq_bot_iff_finrank_eq_add [FiniteDimensional F V] {Y Z : Submodule F V}
    (hYZ : Y ⊔ Z = ⊤) :
    Y ⊓ Z = ⊥ ↔ Module.finrank F V = Module.finrank F Y + Module.finrank F Z := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq Y Z
  rw [hYZ, finrank_top] at h
  rw [← Submodule.finrank_eq_zero (R := F) (S := Y ⊓ Z)]
  omega

/-- **Existence of complements**: every subspace of a finite-dimensional space admits a complement.
-/
theorem exists_complement_subspace [FiniteDimensional F V] (Y : Submodule F V) :
    ∃ Z : Submodule F V, Y ⊔ Z = ⊤ ∧ Y ⊓ Z = ⊥ := by
  obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl Y
  exact ⟨Z, hZ.sup_eq_top, hZ.inf_eq_bot⟩

/-- **Basis of a quotient space**: extending a basis of `W` to a basis of `V` projects the remaining
basis vectors to a basis of `V ⧸ W`. -/
theorem quotient_basis_of_basis_extension {k r : ℕ} (W : Submodule F V)
    (b : Module.Basis (Fin (k + r)) F V)
    (hW : Submodule.span F (Set.range (fun i : Fin k ↦ b (Fin.castAdd r i))) = W) :
    LinearIndependent F (fun j : Fin r ↦ Submodule.mkQ W (b (Fin.natAdd k j))) ∧
    Submodule.span F
      (Set.range (fun j : Fin r ↦ Submodule.mkQ W (b (Fin.natAdd k j)))) = ⊤ := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ j : Fin r, c j • b (Fin.natAdd k j)) ∈ W := by
      rw [← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sum]
      simpa [map_smul] using hc
    rw [← hW, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨d, hd⟩ := hmem
    have hsum : ∑ t : Fin (k + r),
        (Fin.addCases (motive := fun _ ↦ F) (fun i ↦ -d i) c t) • b t = 0 := by
      rw [Fin.sum_univ_add]
      simp [Fin.addCases_left, Fin.addCases_right, neg_smul, Finset.sum_neg_distrib, hd]
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum
    intro j
    simpa [Fin.addCases_right] using h0 (Fin.natAdd k j)
  · rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W q
    have hx : x = (∑ i : Fin k, b.repr x (Fin.castAdd r i) • b (Fin.castAdd r i)) +
        ∑ j : Fin r, b.repr x (Fin.natAdd k j) • b (Fin.natAdd k j) := by
      have hsum := Fin.sum_univ_add (fun t : Fin (k + r) ↦ b.repr x t • b t)
      rw [b.sum_repr] at hsum
      exact hsum
    rw [hx, map_add, map_sum, map_sum]
    have hfirst : (∑ i : Fin k, Submodule.mkQ W (b.repr x (Fin.castAdd r i) •
        b (Fin.castAdd r i))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, Submodule.mkQ_apply]
      have hmem : b (Fin.castAdd r i) ∈ W := hW ▸ Submodule.subset_span ⟨i, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero W).mpr hmem, smul_zero]
    rw [hfirst, zero_add]
    exact Submodule.sum_mem _ fun j _ ↦ by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Dimension of a quotient space**: `dim V = dim W + dim (V ⧸ W)` for any subspace `W` of a
finite-dimensional vector space `V`. -/
theorem finrank_eq_finrank_add_finrank_quotient [FiniteDimensional F V] (W : Submodule F V) :
    Module.finrank F V = Module.finrank F W + Module.finrank F (V ⧸ W) := by
  have := Submodule.finrank_quotient_add_finrank W
  omega

/-- **Existence of a Hamel basis**: every vector space over a field admits a Hamel basis. -/
theorem exists_hamelBasis : ∃ B : Set V, IsHamelBasis F B := by
  obtain ⟨B, -, hspan, hli⟩ := exists_linearIndependent F (Set.univ : Set V)
  exact ⟨B, (isHamelBasis_iff_linIndep_and_span B).mpr ⟨hli, by simpa using hspan⟩⟩

end Chapter4

/-! ## Chapter 5: Linear transformations and matrices -/

section Chapter5

variable {F : Type*} [Field F]
variable {V W Y Z : Type*}
variable [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Y] [Module F Y]
variable [AddCommGroup Z] [Module F Z]

/-- A linear map `T : V →ₗ[F] W` is invertible if it has a two-sided linear inverse. -/
def IsInvertibleLinearMap (T : V →ₗ[F] W) : Prop :=
  ∃ R : W →ₗ[F] V, R ∘ₗ T = LinearMap.id ∧ T ∘ₗ R = LinearMap.id

/-- Two square matrices `A, B` are similar if `B = Q⁻¹ * A * Q` for some invertible `Q`. -/
def MatrixSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ B = Q⁻¹ * A * Q

/-- Two linear operators `S, T : V →ₗ[F] V` are similar if `T = Q⁻¹ ∘ S ∘ Q` for some
automorphism `Q : V ≃ₗ[F] V`. -/
def LinearMapSimilar (S T : V →ₗ[F] V) : Prop :=
  ∃ Q : V ≃ₗ[F] V, T = Q.symm.toLinearMap ∘ₗ S ∘ₗ Q.toLinearMap

/-- **Vector space of linear maps**: the linear maps `V → W` form a subspace of the function space
`V → W`. -/
theorem linearMap_subspace_of_functions :
    IsSubspace F {f : V → W | ∀ (κ : F) (x y : V), f (κ • x + y) = κ • f x + f y} := by
  refine ⟨{
    carrier := {f : V → W | ∀ (κ : F) (x y : V), f (κ • x + y) = κ • f x + f y}
    zero_mem' := fun κ _ _ ↦ by simp
    add_mem' := fun {f g} hf hg κ x y ↦ by
      simp only [Pi.add_apply, hf κ x y, hg κ x y, smul_add]
      abel
    smul_mem' := fun c {f} hf κ x y ↦ by
      simp only [Pi.smul_apply, hf κ x y, smul_add, smul_comm c κ]
  }, rfl⟩

/-- **Range is spanned by the image of a spanning set**: if `S` spans `V`, then `T(S)` spans `range
T`. -/
theorem range_eq_span_image (T : V →ₗ[F] W) {S : Set V} (hS : Submodule.span F S = ⊤) :
    LinearMap.range T = Submodule.span F (T '' S) := by
  rw [← Submodule.map_top, ← hS, LinearMap.map_span]

/-- **Dimension Theorem / Rank–Nullity Theorem**: `nullity(T) + rank(T) = dim(V)`. -/
theorem rank_nullity [FiniteDimensional F V] (T : V →ₗ[F] W) :
    Module.finrank F (LinearMap.ker T) + Module.finrank F (LinearMap.range T) =
      Module.finrank F V := by
  have := LinearMap.finrank_range_add_finrank_ker T
  omega

/-- **Kernel criterion for injectivity**: a linear map is injective if and only if its kernel is
`{0}`. -/
theorem injective_iff_ker_eq_bot (T : V →ₗ[F] W) :
    Function.Injective T ↔ LinearMap.ker T = ⊥ :=
  LinearMap.ker_eq_bot.symm

/-- **Injective ⇔ surjective ⇔ full rank in equal dimensions**: for a linear map between
finite-dimensional spaces of equal dimension, injectivity, surjectivity, and full rank are
equivalent. -/
theorem tfae_injective_surjective_rank_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (hdim : Module.finrank F V = Module.finrank F W) (T : V →ₗ[F] W) :
    List.TFAE
      [ Function.Injective T,
        Function.Surjective T,
        Module.finrank F (LinearMap.range T) = Module.finrank F V ] := by
  tfae_have 1 → 3 := fun hinj ↦ by
    have hker : LinearMap.ker T = ⊥ := (injective_iff_ker_eq_bot T).mp hinj
    have h := rank_nullity T
    rw [hker, finrank_bot, zero_add] at h
    exact h
  tfae_have 3 → 2 := fun hrank ↦ by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (hrank.trans hdim)
  tfae_have 2 → 1 := fun hsurj ↦ by
    have h := rank_nullity T
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hdim] at h
    have hker0 : Module.finrank F (LinearMap.ker T) = 0 := by omega
    exact (injective_iff_ker_eq_bot T).mpr (Submodule.finrank_eq_zero.mp hker0)
  tfae_finish

/-- **Linear extension from a basis**: a linear map is uniquely determined by its values on a basis.
-/
theorem existsUnique_linearMap_on_basis {ι : Type*} (b : Module.Basis ι F V) (w : ι → W) :
    ∃! T : V →ₗ[F] W, ∀ i, T (b i) = w i :=
  ⟨b.constr F w, fun i ↦ b.constr_basis F w i,
    fun T hT ↦ b.ext fun i ↦ by rw [hT, b.constr_basis]⟩

/-- **Matrix of a sum**: `[R + T]_D^C = [R]_D^C + [T]_D^C`. -/
theorem toMatrix_add {m n : ℕ} (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W)
    (R T : V →ₗ[F] W) :
    LinearMap.toMatrix D C (R + T) = LinearMap.toMatrix D C R + LinearMap.toMatrix D C T :=
  map_add (LinearMap.toMatrix D C) R T

/-- **Matrix of a scalar multiple**: `[κ • T]_D^C = κ • [T]_D^C`. -/
theorem toMatrix_smul {m n : ℕ} (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W)
    (κ : F) (T : V →ₗ[F] W) :
    LinearMap.toMatrix D C (κ • T) = κ • LinearMap.toMatrix D C T :=
  map_smul (LinearMap.toMatrix D C) κ T

/-- **Linear maps correspond to matrices**: `T ↦ [T]_D^C` is a bijection
`(V →ₗ[F] W) → Matrix (Fin m) (Fin n) F`. -/
theorem toMatrix_bijective {m n : ℕ} (D : Module.Basis (Fin n) F V)
    (C : Module.Basis (Fin m) F W) :
    Function.Bijective
      (LinearMap.toMatrix D C : (V →ₗ[F] W) → Matrix (Fin m) (Fin n) F) :=
  (LinearMap.toMatrix D C).bijective

/-- **Algebraic laws of composition**: algebraic laws for composition of linear maps. -/
theorem linearMap_comp_laws (κ : F)
    (R R₁ R₂ : V →ₗ[F] W) (S S₁ S₂ : W →ₗ[F] Y) (T : Y →ₗ[F] Z) :
    S ∘ₗ (R₁ + R₂) = S ∘ₗ R₁ + S ∘ₗ R₂ ∧
    (S₁ + S₂) ∘ₗ R = S₁ ∘ₗ R + S₂ ∘ₗ R ∧
    T ∘ₗ (S ∘ₗ R) = (T ∘ₗ S) ∘ₗ R ∧
    (LinearMap.id ∘ₗ R = R ∧ R ∘ₗ LinearMap.id = R) ∧
    (κ • (S ∘ₗ R) = (κ • S) ∘ₗ R ∧ κ • (S ∘ₗ R) = S ∘ₗ (κ • R)) :=
  ⟨LinearMap.comp_add _ _ _, LinearMap.add_comp _ _ _, rfl,
    ⟨LinearMap.id_comp _, LinearMap.comp_id _⟩,
    ⟨(LinearMap.smul_comp _ _ _).symm, (LinearMap.comp_smul _ _ _).symm⟩⟩

/-- **Matrix of a composition**: matrix representation of a composition of linear maps. -/
theorem toMatrix_comp {m n p : ℕ}
    (D : Module.Basis (Fin n) F V) (M : Module.Basis (Fin m) F W) (C : Module.Basis (Fin p) F Y)
    (R : V →ₗ[F] W) (S : W →ₗ[F] Y) :
    LinearMap.toMatrix D C (S ∘ₗ R) =
      LinearMap.toMatrix M C S * LinearMap.toMatrix D M R :=
  LinearMap.toMatrix_comp D M C S R

/-- **Matrix of a composition of operators**: `[S ∘ R]_D^D = [S]_D^D * [R]_D^D` for operators on
`V`. -/
theorem toMatrix_comp_self {n : ℕ} (D : Module.Basis (Fin n) F V) (R S : V →ₗ[F] V) :
    LinearMap.toMatrix D D (S ∘ₗ R) =
      LinearMap.toMatrix D D S * LinearMap.toMatrix D D R :=
  LinearMap.toMatrix_comp D D D S R

/-- **Algebraic laws of matrix multiplication**: distributivity, scalar compatibility, identity laws
for matrix multiplication, and `[id]_D^D = 1`. -/
theorem matrix_algebra_laws {m n p : ℕ} (κ : F) (D : Module.Basis (Fin n) F V)
    (A A₁ A₂ : Matrix (Fin n) (Fin p) F) (B B₁ B₂ : Matrix (Fin m) (Fin n) F) :
    (B * (A₁ + A₂) = B * A₁ + B * A₂ ∧ (B₁ + B₂) * A = B₁ * A + B₂ * A) ∧
    (κ • (B * A) = (κ • B) * A ∧ κ • (B * A) = B * (κ • A)) ∧
    ((1 : Matrix (Fin n) (Fin n) F) * A = A ∧ A * (1 : Matrix (Fin p) (Fin p) F) = A) ∧
    LinearMap.toMatrix D D LinearMap.id = 1 :=
  ⟨⟨Matrix.mul_add _ _ _, Matrix.add_mul _ _ _⟩,
    ⟨(Matrix.smul_mul _ _ _).symm, (Matrix.mul_smul _ _ _).symm⟩,
    ⟨Matrix.one_mul _, Matrix.mul_one _⟩,
    LinearMap.toMatrix_id D⟩

/-- **Coordinates of `T x`**: `[T x]_C = [T]_D^C *ᵥ [x]_D`. -/
theorem repr_apply_eq_mulVec {m n : ℕ}
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W)
    (T : V →ₗ[F] W) (x : V) :
    C.repr (T x) = (LinearMap.toMatrix D C T).mulVec (D.repr x) :=
  (LinearMap.toMatrix_mulVec_repr D C T x).symm

/-- **Inverse of a linear bijection is linear**: the set-theoretic inverse of a bijective linear map
is linear. -/
theorem inverse_of_bijective_is_linear (T : V →ₗ[F] W) (R : W → V)
    (hRT : R ∘ T = id) (hTR : T ∘ R = id) :
    ∀ (κ : F) (w₁ w₂ : W), R (κ • w₁ + w₂) = κ • R w₁ + R w₂ := by
  have hTinj : Function.Injective T := Function.LeftInverse.injective (congrFun hRT)
  have hTR' : ∀ w : W, T (R w) = w := congrFun hTR
  intro κ w₁ w₂
  apply hTinj
  simp only [map_add, map_smul, hTR']

/-- **Isomorphic spaces have equal dimension**: isomorphic vector spaces have the same
finite-dimensionality and dimension. -/
theorem equiv_finiteDimensional_and_finrank (e : V ≃ₗ[F] W) :
    (FiniteDimensional F V ↔ FiniteDimensional F W) ∧
    (FiniteDimensional F V → Module.finrank F V = Module.finrank F W) :=
  ⟨⟨fun _ ↦ Module.Finite.equiv e, fun _ ↦ Module.Finite.equiv e.symm⟩,
    fun _ ↦ e.finrank_eq⟩

/-- **Injective ⇔ invertible ⇔ surjective in equal dimensions**: for a linear map between
finite-dimensional spaces of equal dimension, injectivity, invertibility, and surjectivity are
equivalent. -/
theorem tfae_inj_inv_surj_of_finrank_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (hdim : Module.finrank F V = Module.finrank F W) (T : V →ₗ[F] W) :
    List.TFAE [Function.Injective T, IsInvertibleLinearMap T, Function.Surjective T] := by
  tfae_have 1 → 2 := fun hinj ↦ by
    have hsurj := ((tfae_injective_surjective_rank_eq hdim T).out 1 2).mp hinj
    let e := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
    exact ⟨e.symm.toLinearMap, by ext x; exact e.symm_apply_apply x,
      by ext y; exact e.apply_symm_apply y⟩
  tfae_have 2 → 3 := fun ⟨R, _, hTR⟩ y ↦ ⟨R y, LinearMap.congr_fun hTR y⟩
  tfae_have 3 → 1 := ((tfae_injective_surjective_rank_eq hdim T).out 2 1).mp
  tfae_finish

/-- **Injective ⇔ left-invertible**: a linear map is injective if and only if it is
left-invertible. -/
theorem injective_iff_left_invertible (T : V →ₗ[F] W) :
    Function.Injective T ↔ ∃ R : W →ₗ[F] V, R ∘ₗ T = LinearMap.id := by
  constructor
  · intro hinj
    obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl (LinearMap.range T)
    let e : V ≃ₗ[F] LinearMap.range T := LinearEquiv.ofInjective T hinj
    let proj : W →ₗ[F] LinearMap.range T := Submodule.projectionOnto _ _ hZ
    refine ⟨e.symm.toLinearMap ∘ₗ proj, ?_⟩
    ext x
    change e.symm (proj (T x)) = x
    have hmem : T x ∈ LinearMap.range T := ⟨x, rfl⟩
    have hproj : proj (T x) = ⟨T x, hmem⟩ :=
      Submodule.projectionOnto_apply_left hZ ⟨T x, hmem⟩
    rw [hproj]
    exact e.symm_apply_apply x
  · rintro ⟨R, hRT⟩ x y hxy
    have hx := LinearMap.congr_fun hRT x
    have hy := LinearMap.congr_fun hRT y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]

/-- **Surjective ⇔ right-invertible**: a linear map is surjective if and only if it is
right-invertible. -/
theorem surjective_iff_right_invertible (T : V →ₗ[F] W) :
    Function.Surjective T ↔ ∃ R : W →ₗ[F] V, T ∘ₗ R = LinearMap.id := by
  constructor
  · intro hsurj
    let b := Module.Free.chooseBasis F W
    choose v hv using fun i ↦ hsurj (b i)
    refine ⟨b.constr F v, b.ext fun i ↦ ?_⟩
    simp [hv]
  · rintro ⟨R, hTR⟩ y
    exact ⟨R y, LinearMap.congr_fun hTR y⟩

/-- **One-sided invertibility in equal dimensions**: for a linear map between finite-dimensional
spaces of equal dimension, left-invertibility, invertibility, and right-invertibility are
equivalent. -/
theorem tfae_left_inv_right_of_finrank_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (hdim : Module.finrank F V = Module.finrank F W) (T : V →ₗ[F] W) :
    List.TFAE
      [ ∃ R : W →ₗ[F] V, R ∘ₗ T = LinearMap.id,
        IsInvertibleLinearMap T,
        ∃ R : W →ₗ[F] V, T ∘ₗ R = LinearMap.id ] := by
  have h := tfae_inj_inv_surj_of_finrank_eq hdim T
  tfae_have 1 → 2 := fun hL ↦ (h.out 1 2).mp ((injective_iff_left_invertible T).mpr hL)
  tfae_have 2 → 3 := fun hI ↦ (surjective_iff_right_invertible T).mp ((h.out 2 3).mp hI)
  tfae_have 3 → 1 := fun hR ↦
    (injective_iff_left_invertible T).mp
      ((h.out 3 1).mp ((surjective_iff_right_invertible T).mpr hR))
  tfae_finish

/-- **Rank of a composition**: composing with linear maps does not increase rank, and composing with
bijective linear maps preserves rank. -/
theorem rank_comp_le_and_eq_of_bijective
    [FiniteDimensional F V] [FiniteDimensional F W]
    [FiniteDimensional F Y] [FiniteDimensional F Z]
    (R : V →ₗ[F] W) (T : W →ₗ[F] Y) (S : Y →ₗ[F] Z) :
    Module.finrank F (LinearMap.range (S ∘ₗ T ∘ₗ R)) ≤
      Module.finrank F (LinearMap.range T) ∧
    (Function.Bijective S → Function.Bijective R →
      Module.finrank F (LinearMap.range (S ∘ₗ T ∘ₗ R)) =
        Module.finrank F (LinearMap.range T)) := by
  have hrange : LinearMap.range (S ∘ₗ T ∘ₗ R) = (LinearMap.range (T ∘ₗ R)).map S := by
    rw [LinearMap.range_comp]
  constructor
  · rw [hrange]
    exact (Submodule.finrank_map_le S _).trans
      (Submodule.finrank_mono (LinearMap.range_comp_le_range R T))
  · intro hS hR
    have hTR : LinearMap.range (T ∘ₗ R) = LinearMap.range T := by
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hR.2, Submodule.map_top]
    rw [hrange, hTR]
    let e := LinearEquiv.ofInjective (S.comp (LinearMap.range T).subtype)
      (hS.1.comp Subtype.val_injective)
    have hrg : LinearMap.range (S.comp (LinearMap.range T).subtype) =
        (LinearMap.range T).map S := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← hrg]
    exact e.finrank_eq.symm

/-- **Matrix criterion for invertibility**: a linear map between `n`-dimensional spaces is
invertible if and only if its matrix is invertible, and `[T⁻¹]_C^D = ([T]_D^C)⁻¹`. -/
theorem isInvertible_iff_toMatrix_isUnit {n : ℕ}
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin n) F W) (T : V →ₗ[F] W) :
    (IsInvertibleLinearMap T ↔ IsUnit (LinearMap.toMatrix D C T)) ∧
    (∀ e : V ≃ₗ[F] W,
      LinearMap.toMatrix C D e.symm.toLinearMap = (LinearMap.toMatrix D C e.toLinearMap)⁻¹) := by
  constructor
  · constructor
    · rintro ⟨R, hRT, hTR⟩
      have h1 : LinearMap.toMatrix C D R * LinearMap.toMatrix D C T = 1 := by
        rw [← LinearMap.toMatrix_comp D C D R T, hRT, LinearMap.toMatrix_id]
      have h2 : LinearMap.toMatrix D C T * LinearMap.toMatrix C D R = 1 := by
        rw [← LinearMap.toMatrix_comp C D C T R, hTR, LinearMap.toMatrix_id]
      exact ⟨⟨LinearMap.toMatrix D C T, LinearMap.toMatrix C D R, h2, h1⟩, rfl⟩
    · rintro ⟨u, hu⟩
      let R : W →ₗ[F] V := (LinearMap.toMatrix C D).symm (u⁻¹ : Matrix (Fin n) (Fin n) F)
      refine ⟨R, ?_, ?_⟩
      · apply (LinearMap.toMatrix D D).injective
        rw [LinearMap.toMatrix_comp D C D R T, LinearMap.toMatrix_id, ← hu]
        simp [R]
      · apply (LinearMap.toMatrix C C).injective
        rw [LinearMap.toMatrix_comp C D C T R, LinearMap.toMatrix_id, ← hu]
        simp [R]
  · intro e
    have h1 : LinearMap.toMatrix C D e.symm.toLinearMap *
        LinearMap.toMatrix D C e.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp D C D]
      have hcomp : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [hcomp, LinearMap.toMatrix_id]
    exact (Matrix.inv_eq_left_inv h1).symm

/-- **Classification of vector spaces by basis cardinality**: two vector spaces over `F` are
isomorphic if and only if they have bases of the same cardinality. -/
theorem nonempty_linearEquiv_iff_basis_equiv :
    Nonempty (V ≃ₗ[F] W) ↔
      ∃ (B₁ : Set V) (B₂ : Set W),
        IsHamelBasis F B₁ ∧ IsHamelBasis F B₂ ∧ Nonempty (B₁ ≃ B₂) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨B₁, hB₁⟩ := exists_hamelBasis (F := F) (V := V)
    rw [isHamelBasis_iff_linIndep_and_span] at hB₁
    let B₂ : Set W := e '' B₁
    have hB₂ : IsHamelBasis F B₂ := by
      rw [isHamelBasis_iff_linIndep_and_span]
      refine ⟨?_, ?_⟩
      · have hli : LinearIndependent F (fun x : B₁ ↦ e x.1) :=
          hB₁.1.map' e.toLinearMap e.ker
        let σ : B₁ ≃ B₂ := Equiv.Set.image e B₁ e.injective
        have hcomp : ((↑) : B₂ → W) ∘ σ = fun x : B₁ ↦ e x.1 := by ext x; rfl
        have hli' : LinearIndependent F (((↑) : B₂ → W) ∘ σ) := hcomp ▸ hli
        exact (linearIndependent_equiv σ).mp hli'
      · change Submodule.span F (e.toLinearMap '' B₁) = ⊤
        rw [← LinearMap.map_span, hB₁.2, Submodule.map_top, e.range]
    exact ⟨B₁, B₂, (isHamelBasis_iff_linIndep_and_span B₁).mpr hB₁, hB₂,
      ⟨Equiv.Set.image e B₁ e.injective⟩⟩
  · rintro ⟨B₁, B₂, hB₁, hB₂, ⟨σ⟩⟩
    rw [isHamelBasis_iff_linIndep_and_span] at hB₁ hB₂
    let b₁ : Module.Basis B₁ F V := Module.Basis.mk hB₁.1 (by simpa using hB₁.2.ge)
    let b₂ : Module.Basis B₂ F W := Module.Basis.mk hB₂.1 (by simpa using hB₂.2.ge)
    exact ⟨b₁.equiv b₂ σ⟩

/-- **Finite-dimensional spaces are coordinate spaces**: every finite-dimensional vector space `V`
is isomorphic to `Fin (dim V) → F`. -/
theorem nonempty_linearEquiv_fin_fun [FiniteDimensional F V] :
    Nonempty (V ≃ₗ[F] (Fin (Module.finrank F V) → F)) :=
  ⟨(Module.finBasis F V).equivFun⟩

/-- **Standard representation**: the standard coordinate representation `ϱ_D` associated to an
ordered basis `D` is a linear isomorphism. -/
theorem standard_representation_bijective {n : ℕ} (D : Module.Basis (Fin n) F V) :
    Function.Bijective (D.equivFun : V → (Fin n → F)) :=
  D.equivFun.bijective

/-- **Dimension of the space of linear maps**: `dim L(V, W) = dim W * dim V`. -/
theorem finrank_linearMap_eq_mul [FiniteDimensional F V] [FiniteDimensional F W] :
    Module.finrank F (V →ₗ[F] W) = Module.finrank F W * Module.finrank F V := by
  rw [Module.finrank_linearMap, mul_comm]

/-- **First Isomorphism Theorem**: if `T : V →ₗ[F] W` is surjective, then
`V ⧸ ker T ≃ₗ[F] W` via the induced map. -/
theorem first_isomorphism_theorem (T : V →ₗ[F] W) (hT : Function.Surjective T) :
    ∃ e : (V ⧸ LinearMap.ker T) ≃ₗ[F] W,
      e.toLinearMap ∘ₗ Submodule.mkQ (LinearMap.ker T) = T :=
  ⟨LinearMap.quotKerEquivOfSurjective T hT, by ext x; rfl⟩

/-- **Change of coordinate matrix**: the change of coordinate matrix `Q = [I_V]_D^C` is invertible
with `Q⁻¹ = [I_V]_C^D`, and `[v]_C = Q *ᵥ [v]_D`. -/
theorem change_of_coord_matrix {n : ℕ} (D C : Module.Basis (Fin n) F V) :
    let Q := LinearMap.toMatrix D C (LinearMap.id : V →ₗ[F] V)
    IsUnit Q ∧
    Q⁻¹ = LinearMap.toMatrix C D (LinearMap.id : V →ₗ[F] V) ∧
    ∀ v : V, C.repr v = Q.mulVec (D.repr v) := by
  have h := isInvertible_iff_toMatrix_isUnit D C (LinearMap.id : V →ₗ[F] V)
  refine ⟨h.1.mp ⟨LinearMap.id, rfl, rfl⟩, ?_, ?_⟩
  · exact (h.2 (LinearEquiv.refl F V)).symm
  · intro v
    exact repr_apply_eq_mulVec D C LinearMap.id v

/-- **Change of basis formula**: change of basis formula `[T]_D^D = Q⁻¹ * [T]_C^C * Q` where `Q =
[I_V]_D^C`. -/
theorem change_of_basis_matrix_operator {n : ℕ} (D C : Module.Basis (Fin n) F V)
    (T : V →ₗ[F] V) :
    let Q := LinearMap.toMatrix D C (LinearMap.id : V →ₗ[F] V)
    LinearMap.toMatrix D D T = Q⁻¹ * LinearMap.toMatrix C C T * Q := by
  dsimp only
  rw [(change_of_coord_matrix D C).2.1]
  rw [← LinearMap.toMatrix_comp C C D LinearMap.id T,
    ← LinearMap.toMatrix_comp D C D (LinearMap.id ∘ₗ T) LinearMap.id]
  simp

/-- **Dual basis**: the dual basis `D#` of an ordered basis `D` is a basis of `V#` satisfying
`γ_j(d_i) = δ_{ij}`. -/
theorem dual_basis_isHamelBasis {n : ℕ} (D : Module.Basis (Fin n) F V) :
    IsHamelBasis F (Set.range D.dualBasis) ∧
    ∀ i j : Fin n, D.dualBasis j (D i) = if i = j then 1 else 0 := by
  refine ⟨(isHamelBasis_iff_linIndep_and_span _).mpr ⟨?_, D.dualBasis.span_eq⟩,
    fun i j ↦ D.dualBasis_apply_self j i⟩
  let σ : Fin n ≃ Set.range D.dualBasis :=
    Equiv.ofInjective D.dualBasis D.dualBasis.linearIndependent.injective
  have hcomp : ((↑) : Set.range D.dualBasis → Module.Dual F V) ∘ σ = D.dualBasis := by
    ext i; rfl
  have hli := D.dualBasis.linearIndependent
  rw [← hcomp] at hli
  exact (linearIndependent_equiv σ).mp hli

/-- **Matrix of the adjoint map**: the matrix of the dual map `T#` relative to the dual bases is the
transpose of the matrix of `T`. -/
theorem toMatrix_dualMap {m n : ℕ}
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W) (T : V →ₗ[F] W) :
    LinearMap.toMatrix C.dualBasis D.dualBasis T.dualMap = (LinearMap.toMatrix D C T)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
  have h1 : D.dualBasis.repr (T.dualMap (C.dualBasis j)) i =
      T.dualMap (C.dualBasis j) (D i) := by
    have hsum := D.dualBasis.sum_repr (T.dualMap (C.dualBasis j))
    have heval := congrArg (fun f : Module.Dual F V ↦ f (D i)) hsum
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      D.dualBasis_apply_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at heval
    exact heval
  rw [h1, LinearMap.dualMap_apply]
  have hsum := C.sum_repr (T (D i))
  have heval := congrArg (C.dualBasis j) hsum
  simp only [map_sum, map_smul, smul_eq_mul, C.dualBasis_apply_self, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
  exact heval.symm

end Chapter5

/-! ## Chapter 6: Matrix operations and systems of linear equations -/

section Chapter6

variable {F : Type*} [Field F]

/-- Elementary row operation Type 1: interchange rows `p` and `q`. -/
def rowSwap {m n : ℕ} (p q : Fin m) (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F :=
  fun i j ↦ A (Equiv.swap p q i) j

/-- Elementary row operation Type 2: multiply row `p` by `κ`. -/
def rowScale {m n : ℕ} (p : Fin m) (κ : F) (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F :=
  fun i j ↦ if i = p then κ * A i j else A i j

/-- Elementary row operation Type 3: add `κ` times row `p` to row `q`. -/
def rowAddMul {m n : ℕ} (p q : Fin m) (κ : F) (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F :=
  fun i j ↦ if i = q then A i j + κ * A p j else A i j

/-- Elementary matrix of Type 1 (row swap). -/
def elemSwap {m : ℕ} (p q : Fin m) : Matrix (Fin m) (Fin m) F :=
  rowSwap p q 1

/-- Elementary matrix of Type 2 (row scaling). -/
def elemScale {m : ℕ} (p : Fin m) (κ : F) : Matrix (Fin m) (Fin m) F :=
  rowScale p κ 1

/-- Elementary matrix of Type 3 (row addition). -/
def elemAddMul {m : ℕ} (p q : Fin m) (κ : F) : Matrix (Fin m) (Fin m) F :=
  rowAddMul p q κ 1

/-- A square matrix is an elementary matrix if it is obtained from `I_m` by a single valid
elementary row operation. -/
def IsElemMatrix {m : ℕ} (E : Matrix (Fin m) (Fin m) F) : Prop :=
  (∃ p q : Fin m, p ≠ q ∧ E = elemSwap p q) ∨
  (∃ (p : Fin m) (κ : F), κ ≠ 0 ∧ E = elemScale p κ) ∨
  (∃ (p q : Fin m) (κ : F), p ≠ q ∧ E = elemAddMul p q κ)

/-- A square matrix is a finite product of elementary matrices. -/
def IsElemProduct {m : ℕ} (B : Matrix (Fin m) (Fin m) F) : Prop :=
  ∃ L : List (Matrix (Fin m) (Fin m) F), (∀ E ∈ L, IsElemMatrix E) ∧ B = L.prod

/-- The rank of a matrix `A` is `rank(L_A)`. -/
def matrixRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : ℕ :=
  Module.finrank F (LinearMap.range (Matrix.mulVecLin A))

/-- The column space of `A`. -/
def colSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin m → F) :=
  Submodule.span F (Set.range (fun j i ↦ A i j))

/-- The row space of `A`. -/
def rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range A)

/-- The block matrix `diag(I_r, 0)` of size `m × n`. -/
def diagBlock (m n r : ℕ) : Matrix (Fin m) (Fin n) F :=
  fun i j ↦ if i.1 = j.1 ∧ i.1 < r then 1 else 0

/-- The solution set `{x | A x = b}` of a linear system. -/
def solSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) : Set (Fin n → F) :=
  {x : Fin n → F | A.mulVec x = b}

/-- The augmented matrix `[A | b]`. -/
def augmentVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) :
    Matrix (Fin m) (Fin (n + 1)) F :=
  fun i j ↦ Fin.lastCases (b i) (fun k ↦ A i k) j

/-- Reduced row echelon form (RREF) of a matrix. -/
def IsRREF {m k : ℕ} (M : Matrix (Fin m) (Fin k) F) : Prop :=
  (∀ i₁ i₂ : Fin m, i₁ < i₂ → M i₁ = 0 → M i₂ = 0) ∧
  ∀ i : Fin m, M i ≠ 0 →
    ∃ j : Fin k,
      M i j = 1 ∧
      (∀ j' < j, M i j' = 0) ∧
      (∀ i' : Fin m, i' ≠ i → M i' j = 0) ∧
      (∀ i' < i, ∀ j' : Fin k, M i' j' = 1 ∧ (∀ j'' < j', M i' j'' = 0) → j' < j)

/-- **Row operations as left multiplication**: performing an elementary row operation on `A` equals
left multiplication by the corresponding elementary matrix. -/
theorem elemRowOp_eq_mul_elemMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (p q : Fin m) (κ : F) :
    rowSwap p q A = elemSwap (F := F) p q * A ∧
    rowScale p κ A = elemScale p κ * A ∧
    rowAddMul p q κ A = elemAddMul p q κ * A := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [rowSwap, elemSwap, Matrix.mul_apply, Matrix.one_apply]
  · ext i j
    by_cases hi : i = p
    · subst hi
      simp [rowScale, elemScale, Matrix.mul_apply, Matrix.one_apply, mul_ite, mul_zero]
    · simp [rowScale, elemScale, hi, Matrix.mul_apply, Matrix.one_apply]
  · ext i j
    by_cases hi : i = q
    · subst hi
      simp [rowAddMul, elemAddMul, Matrix.mul_apply, Matrix.one_apply, add_mul,
        Finset.sum_add_distrib]
    · simp [rowAddMul, elemAddMul, hi, Matrix.mul_apply, Matrix.one_apply]

/-- **Inverses of elementary matrices**: every elementary matrix is invertible and its inverse is an
elementary matrix of the same type. -/
theorem elemMatrix_isUnit_and_inv {m : ℕ} (p q : Fin m) (κ : F) :
    (IsUnit (elemSwap (F := F) p q) ∧ (elemSwap (F := F) p q)⁻¹ = elemSwap p q) ∧
    (κ ≠ 0 →
      IsUnit (elemScale (F := F) p κ) ∧ (elemScale (F := F) p κ)⁻¹ = elemScale p κ⁻¹) ∧
    (p ≠ q →
      IsUnit (elemAddMul (F := F) p q κ) ∧
        (elemAddMul (F := F) p q κ)⁻¹ = elemAddMul p q (-κ)) ∧
    (∀ E : Matrix (Fin m) (Fin m) F, IsElemMatrix E → IsUnit E ∧ IsElemMatrix E⁻¹) := by
  have hswap : ∀ (a b : Fin m),
      IsUnit (elemSwap (F := F) a b) ∧ (elemSwap (F := F) a b)⁻¹ = elemSwap a b := by
    intro a b
    have hmul : elemSwap (F := F) a b * elemSwap a b = 1 := by
      rw [← (elemRowOp_eq_mul_elemMatrix (elemSwap (F := F) a b) a b 0).1]
      ext i j
      simp only [rowSwap, elemSwap]
      have hsw : Equiv.swap a b (Equiv.swap a b i) = i := by
        simp
      rw [hsw]
    exact ⟨⟨⟨elemSwap a b, elemSwap a b, hmul, hmul⟩, rfl⟩,
      Matrix.inv_eq_right_inv hmul⟩
  have hscale : ∀ (a : Fin m) (c : F), c ≠ 0 →
      IsUnit (elemScale (F := F) a c) ∧ (elemScale (F := F) a c)⁻¹ = elemScale a c⁻¹ := by
    intro a c hc
    have h1 : elemScale (F := F) a c * elemScale a c⁻¹ = 1 := by
      rw [← (elemRowOp_eq_mul_elemMatrix (elemScale (F := F) a c⁻¹) a a c).2.1]
      ext i j
      by_cases hi : i = a
      · subst hi
        simp [rowScale, elemScale, ← mul_assoc, mul_inv_cancel₀ hc]
      · simp [rowScale, elemScale, hi]
    have h2 : elemScale (F := F) a c⁻¹ * elemScale a c = 1 := by
      rw [← (elemRowOp_eq_mul_elemMatrix (elemScale (F := F) a c) a a c⁻¹).2.1]
      ext i j
      by_cases hi : i = a
      · subst hi
        simp [rowScale, elemScale, ← mul_assoc, inv_mul_cancel₀ hc]
      · simp [rowScale, elemScale, hi]
    exact ⟨⟨⟨elemScale a c, elemScale a c⁻¹, h1, h2⟩, rfl⟩,
      Matrix.inv_eq_right_inv h1⟩
  have hadd : ∀ (a b : Fin m) (c : F), a ≠ b →
      IsUnit (elemAddMul (F := F) a b c) ∧
        (elemAddMul (F := F) a b c)⁻¹ = elemAddMul a b (-c) := by
    intro a b c hab
    have h1 : elemAddMul (F := F) a b c * elemAddMul a b (-c) = 1 := by
      rw [← (elemRowOp_eq_mul_elemMatrix (elemAddMul (F := F) a b (-c)) a b c).2.2]
      ext i j
      by_cases hi : i = b
      · subst hi
        simp [rowAddMul, elemAddMul, hab]
      · simp [rowAddMul, elemAddMul, hi]
    have h2 : elemAddMul (F := F) a b (-c) * elemAddMul a b c = 1 := by
      rw [← (elemRowOp_eq_mul_elemMatrix (elemAddMul (F := F) a b c) a b (-c)).2.2]
      ext i j
      by_cases hi : i = b
      · subst hi
        simp [rowAddMul, elemAddMul, hab]
      · simp [rowAddMul, elemAddMul, hi]
    exact ⟨⟨⟨elemAddMul a b c, elemAddMul a b (-c), h1, h2⟩, rfl⟩,
      Matrix.inv_eq_right_inv h1⟩
  refine ⟨hswap p q, hscale p κ, hadd p q κ, ?_⟩
  rintro E (⟨a, b, hab, rfl⟩ | ⟨a, c, hc, rfl⟩ | ⟨a, b, c, hab, rfl⟩)
  · exact ⟨(hswap a b).1, Or.inl ⟨a, b, hab, (hswap a b).2⟩⟩
  · exact ⟨(hscale a c hc).1,
      Or.inr (Or.inl ⟨a, c⁻¹, inv_ne_zero hc, (hscale a c hc).2⟩)⟩
  · exact ⟨(hadd a b c hab).1, Or.inr (Or.inr ⟨a, b, -c, hab, (hadd a b c hab).2⟩)⟩

private lemma isElemProduct_one {m : ℕ} : IsElemProduct (1 : Matrix (Fin m) (Fin m) F) :=
  ⟨[], by simp, by simp⟩

private lemma isElemProduct_of_isElem {m : ℕ} {E : Matrix (Fin m) (Fin m) F}
    (hE : IsElemMatrix E) : IsElemProduct E :=
  ⟨[E], by simp [hE], by simp⟩

private lemma isElemProduct_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) F}
    (hA : IsElemProduct A) (hB : IsElemProduct B) : IsElemProduct (A * B) := by
  rcases hA with ⟨L₁, hL₁, rfl⟩
  rcases hB with ⟨L₂, hL₂, rfl⟩
  exact ⟨L₁ ++ L₂, fun E hE ↦ (List.mem_append.mp hE).elim (hL₁ E) (hL₂ E), by simp⟩

private lemma mat_inv_mul_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : IsUnit A) :
    A⁻¹ * A = 1 := by
  rcases hA with ⟨u, rfl⟩
  have hinv : (u : Matrix (Fin n) (Fin n) F)⁻¹ = (u⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) :=
    Matrix.inv_eq_right_inv u.mul_inv
  rw [hinv]
  exact u.inv_mul

private lemma mat_mul_inv_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : IsUnit A) :
    A * A⁻¹ = 1 := by
  rcases hA with ⟨u, rfl⟩
  have hinv : (u : Matrix (Fin n) (Fin n) F)⁻¹ = (u⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) :=
    Matrix.inv_eq_right_inv u.mul_inv
  rw [hinv]
  exact u.mul_inv

private lemma isElemProduct_isUnit {m : ℕ} {B : Matrix (Fin m) (Fin m) F}
    (hB : IsElemProduct B) : IsUnit B := by
  rcases hB with ⟨L, hL, rfl⟩
  induction L with
  | nil => simp
  | cons E L ih =>
    rw [List.prod_cons]
    have hE : IsUnit E := by
      rcases m with _ | m
      · exact ⟨⟨E, E, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
      · exact ((elemMatrix_isUnit_and_inv (F := F) (0 : Fin (m + 1)) 0 0).2.2.2 E
          (hL E List.mem_cons_self)).1
    exact hE.mul (ih fun E' hE' ↦ hL E' (List.mem_cons_of_mem E hE'))

private lemma isElemProduct_inv {m : ℕ} {B : Matrix (Fin m) (Fin m) F}
    (hB : IsElemProduct B) : IsElemProduct B⁻¹ := by
  rcases hB with ⟨L, hL, rfl⟩
  induction L with
  | nil =>
    simpa using isElemProduct_one (F := F) (m := m)
  | cons E L ih =>
    rw [List.prod_cons]
    have hE_unit : IsUnit E :=
      isElemProduct_isUnit (isElemProduct_of_isElem (hL E List.mem_cons_self))
    have hL_unit : IsUnit L.prod :=
      isElemProduct_isUnit ⟨L, fun E' hE' ↦ hL E' (List.mem_cons_of_mem E hE'), rfl⟩
    have hinv : (E * L.prod)⁻¹ = L.prod⁻¹ * E⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc L.prod, mat_mul_inv_of_isUnit hL_unit,
        Matrix.one_mul, mat_mul_inv_of_isUnit hE_unit]
    rw [hinv]
    have hEinv : IsElemMatrix E⁻¹ := by
      rcases m with _ | m
      · rcases hL E List.mem_cons_self with ⟨p, _⟩ | ⟨p, _⟩ | ⟨p, _⟩ <;>
          exact Fin.elim0 p
      · exact ((elemMatrix_isUnit_and_inv (F := F) (0 : Fin (m + 1)) 0 0).2.2.2 E
          (hL E List.mem_cons_self)).2
    exact isElemProduct_mul (ih fun E' hE' ↦ hL E' (List.mem_cons_of_mem E hE'))
      (isElemProduct_of_isElem hEinv)

/-- **Rank of a map equals rank of its matrix**: the rank of a linear map equals the rank of its
matrix relative to any ordered bases. -/
theorem finrank_range_eq_matrixRank {m n : ℕ} {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W) (T : V →ₗ[F] W) :
    Module.finrank F (LinearMap.range T) = matrixRank (LinearMap.toMatrix D C T) := by
  have : FiniteDimensional F V := Module.Finite.of_basis D
  have : FiniteDimensional F W := Module.Finite.of_basis C
  have hcomp : Matrix.mulVecLin (LinearMap.toMatrix D C T) =
      C.equivFun.toLinearMap ∘ₗ T ∘ₗ D.equivFun.symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    ext i
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearEquiv.coe_coe]
    have h := repr_apply_eq_mulVec D C T (D.equivFun.symm v)
    have hi := congrFun h i
    have hrepr : (D.repr (D.equivFun.symm v) : Fin n → F) = v := by
      ext j
      change D.equivFun (D.equivFun.symm v) j = v j
      rw [D.equivFun.apply_symm_apply]
    rw [hrepr] at hi
    exact hi.symm
  rw [matrixRank, hcomp]
  exact ((rank_comp_le_and_eq_of_bijective D.equivFun.symm.toLinearMap T
    C.equivFun.toLinearMap).2 C.equivFun.bijective D.equivFun.symm.bijective).symm

/-- **Rank of a product**: `rank(A * B) ≤ min(rank(A), rank(B))`. -/
theorem matrixRank_mul_le {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin p) F) :
    matrixRank (A * B) ≤ min (matrixRank A) (matrixRank B) := by
  rw [matrixRank, matrixRank, matrixRank, Matrix.mulVecLin_mul, le_min_iff]
  constructor
  · exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  · rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _

/-- **Rank is invariant under invertible factors**: multiplying on the left or right by invertible
matrices preserves rank. -/
theorem matrixRank_mul_isUnit {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F)
    (R : Matrix (Fin m) (Fin m) F) (S : Matrix (Fin n) (Fin n) F)
    (hR : IsUnit R) (hS : IsUnit S) :
    matrixRank A = matrixRank (R * A) ∧
    matrixRank A = matrixRank (A * S) ∧
    matrixRank A = matrixRank (R * A * S) := by
  have hRbij : Function.Bijective (Matrix.mulVecLin R) := by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨R⁻¹.mulVec y, ?_⟩⟩
    · have h1 := congrArg (Matrix.mulVec R⁻¹) h
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        mat_inv_mul_of_isUnit hR, Matrix.one_mulVec] at h1
      exact h1
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        mat_mul_inv_of_isUnit hR, Matrix.one_mulVec]
  have hSbij : Function.Bijective (Matrix.mulVecLin S) := by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨S⁻¹.mulVec y, ?_⟩⟩
    · have h1 := congrArg (Matrix.mulVec S⁻¹) h
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        mat_inv_mul_of_isUnit hS, Matrix.one_mulVec] at h1
      exact h1
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        mat_mul_inv_of_isUnit hS, Matrix.one_mulVec]
  have h1 : matrixRank (R * A) = matrixRank A := by
    rw [matrixRank, matrixRank, Matrix.mulVecLin_mul]
    have h := (rank_comp_le_and_eq_of_bijective LinearMap.id (Matrix.mulVecLin A)
      (Matrix.mulVecLin R)).2 hRbij Function.bijective_id
    simpa using h
  have h2 : matrixRank (A * S) = matrixRank A := by
    rw [matrixRank, matrixRank, Matrix.mulVecLin_mul]
    have h := (rank_comp_le_and_eq_of_bijective (Matrix.mulVecLin S) (Matrix.mulVecLin A)
      LinearMap.id).2 Function.bijective_id hSbij
    simpa using h
  have h3 : matrixRank (R * A * S) = matrixRank A := by
    rw [matrixRank, matrixRank, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    exact (rank_comp_le_and_eq_of_bijective (Matrix.mulVecLin S) (Matrix.mulVecLin A)
      (Matrix.mulVecLin R)).2 hRbij hSbij
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- **Rank is invariant under elementary operations**: elementary row and column operations preserve
matrix rank. -/
theorem elemOp_preserves_matrixRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (E : Matrix (Fin m) (Fin m) F) (E' : Matrix (Fin n) (Fin n) F)
    (hE : IsElemMatrix E) (hE' : IsElemMatrix E') :
    matrixRank (E * A) = matrixRank A ∧ matrixRank (A * E') = matrixRank A := by
  have hEu : IsUnit E := isElemProduct_isUnit (isElemProduct_of_isElem hE)
  have hE'u : IsUnit E' := isElemProduct_isUnit (isElemProduct_of_isElem hE')
  exact ⟨(matrixRank_mul_isUnit A E E' hEu hE'u).1.symm,
    (matrixRank_mul_isUnit A E E' hEu hE'u).2.1.symm⟩

private lemma range_mulVecLin_eq_colSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    LinearMap.range (Matrix.mulVecLin A) = colSpace A := by
  have hspan : Submodule.span F (Set.range (Pi.basisFun F (Fin n))) = ⊤ :=
    (Pi.basisFun F (Fin n)).span_eq
  rw [range_eq_span_image (Matrix.mulVecLin A) hspan, colSpace]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]

/-- **Rank equals column rank**: `rank(A) = dim(Col(A))`. -/
theorem matrixRank_eq_finrank_colSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matrixRank A = Module.finrank F (colSpace A) := by
  rw [matrixRank, range_mulVecLin_eq_colSpace]

private lemma mul_elemSwap_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (p q : Fin n) :
    A * elemSwap (F := F) p q = fun i j ↦ A i (Equiv.swap p q j) := by
  ext i j
  simp [elemSwap, rowSwap, Matrix.mul_apply, Matrix.one_apply, Equiv.swap_apply_eq_iff]

private lemma mul_elemAddMul_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (p q : Fin n) (κ : F) (hpq : p ≠ q) :
    A * elemAddMul (F := F) p q κ = fun i j ↦ if j = p then A i p + κ * A i q else A i j := by
  ext i j
  simp only [Matrix.mul_apply, elemAddMul, rowAddMul, Matrix.one_apply]
  have hterm : ∀ k : Fin n,
      A i k * (if k = q then (if k = j then 1 else 0) + κ * (if p = j then 1 else 0)
        else if k = j then 1 else 0) =
      (if k = j then A i k else 0) + (if k = q ∧ p = j then κ * A i q else 0) := by
    intro k
    by_cases hkq : k = q <;> by_cases hkj : k = j <;> by_cases hpj : p = j <;>
      simp_all [mul_comm]
  simp_rw [hterm, Finset.sum_add_distrib]
  by_cases hjp : j = p
  · subst hjp
    simp
  · have hpj : p ≠ j := Ne.symm hjp
    simp [hjp, hpj]

/-- **Reduction of the top-left entry**: any nonzero matrix can be reduced by elementary row and
column operations so that its `(0, 0)` entry is `1` and all other entries in row `0` and column `0`
are `0`. -/
theorem nonzero_matrix_elem_reduce_top_left {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) F) (hA : A ≠ 0) :
    ∃ (B : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F),
      IsElemProduct B ∧ IsElemProduct C ∧
      (B * A * C) 0 0 = 1 ∧
      (∀ j : Fin (n + 1), j ≠ 0 → (B * A * C) 0 j = 0) ∧
      (∀ i : Fin (m + 1), i ≠ 0 → (B * A * C) i 0 = 0) := by
  have hex : ∃ i₀ j₀, A i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (by ext i j; exact h i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  let B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    if i₀ = 0 then 1 else elemSwap 0 i₀
  have hB₀ : IsElemProduct B₀ := by
    by_cases h : i₀ = 0
    · simpa [B₀, h] using isElemProduct_one (F := F) (m := m + 1)
    · simpa [B₀, h] using isElemProduct_of_isElem
        (Or.inl ⟨0, i₀, Ne.symm h, rfl⟩ : IsElemMatrix (elemSwap (F := F) 0 i₀))
  let C₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    if j₀ = 0 then 1 else elemSwap 0 j₀
  have hC₀ : IsElemProduct C₀ := by
    by_cases h : j₀ = 0
    · simpa [C₀, h] using isElemProduct_one (F := F) (m := n + 1)
    · simpa [C₀, h] using isElemProduct_of_isElem
        (Or.inl ⟨0, j₀, Ne.symm h, rfl⟩ : IsElemMatrix (elemSwap (F := F) 0 j₀))
  let A₁ := B₀ * A * C₀
  have hA₁00 : A₁ 0 0 ≠ 0 := by
    have h1 : (B₀ * A) 0 j₀ = A i₀ j₀ := by
      by_cases h : i₀ = 0
      · subst h; simp [B₀]
      · simp only [B₀, h, ↓reduceIte, ← (elemRowOp_eq_mul_elemMatrix A 0 i₀ 0).1, rowSwap]
        simp
    have h2 : (B₀ * A * C₀) 0 0 = (B₀ * A) 0 j₀ := by
      by_cases h : j₀ = 0
      · subst h; simp [C₀]
      · simp only [C₀, h, ↓reduceIte, mul_elemSwap_right]
        simp
    rw [show A₁ 0 0 = (B₀ * A * C₀) 0 0 from rfl, h2, h1]
    exact hij
  let B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := elemScale 0 (A₁ 0 0)⁻¹
  have hB₁ : IsElemProduct B₁ := isElemProduct_of_isElem
    (Or.inr (Or.inl ⟨0, (A₁ 0 0)⁻¹, inv_ne_zero hA₁00, rfl⟩))
  let A₂ := B₁ * A₁
  have hA₂00 : A₂ 0 0 = 1 := by
    change (B₁ * A₁) 0 0 = 1
    dsimp only [B₁]
    rw [← (elemRowOp_eq_mul_elemMatrix A₁ 0 0 (A₁ 0 0)⁻¹).2.1]
    simp [rowScale, inv_mul_cancel₀ hA₁00]
  -- Clear column 0 below row 0 via left multiplication
  have hrowClear : ∀ (S : Finset (Fin (m + 1))), (0 : Fin (m + 1)) ∉ S →
      ∃ B₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) F, IsElemProduct B₂ ∧
        (B₂ * A₂) 0 0 = 1 ∧
        (∀ i ∈ S, (B₂ * A₂) i 0 = 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨1, isElemProduct_one, by simpa using hA₂00, by simp⟩
    | @insert a S ha ih =>
      intro h0
      have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ Finset.mem_insert_self a S)
      have h0S : (0 : Fin (m + 1)) ∉ S := fun h ↦ h0 (Finset.mem_insert_of_mem h)
      obtain ⟨B₂, hB₂, h00, hS⟩ := ih h0S
      let E : Matrix (Fin (m + 1)) (Fin (m + 1)) F := elemAddMul 0 a (-((B₂ * A₂) a 0))
      have hE : IsElemProduct E :=
        isElemProduct_of_isElem (Or.inr (Or.inr ⟨0, a, -((B₂ * A₂) a 0), Ne.symm ha0, rfl⟩))
      refine ⟨E * B₂, isElemProduct_mul hE hB₂, ?_, ?_⟩
      · rw [Matrix.mul_assoc, ← (elemRowOp_eq_mul_elemMatrix (B₂ * A₂) 0 a _).2.2]
        simp [rowAddMul, Ne.symm ha0, h00]
      · intro i hi
        rw [Matrix.mul_assoc, ← (elemRowOp_eq_mul_elemMatrix (B₂ * A₂) 0 a _).2.2]
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [rowAddMul, h00]
        · have hia : i ≠ a := fun h ↦ ha (h ▸ hiS)
          simp [rowAddMul, hia, hS i hiS]
  obtain ⟨B₂, hB₂, hA₃00, hA₃col⟩ :=
    hrowClear (Finset.univ.erase 0) (Finset.notMem_erase 0 Finset.univ)
  let A₃ := B₂ * A₂
  -- Clear row 0 right of column 0 via right multiplication
  have hcolClear : ∀ (T : Finset (Fin (n + 1))), (0 : Fin (n + 1)) ∉ T →
      ∃ C₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) F, IsElemProduct C₂ ∧
        (A₃ * C₂) 0 0 = 1 ∧
        (∀ i : Fin (m + 1), i ≠ 0 → (A₃ * C₂) i 0 = 0) ∧
        (∀ j ∈ T, (A₃ * C₂) 0 j = 0) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      refine ⟨1, isElemProduct_one, by simpa [A₃] using hA₃00, ?_, by simp⟩
      intro i hi
      simpa [A₃] using hA₃col i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    | @insert b T hb ih =>
      intro h0
      have hb0 : b ≠ 0 := fun h ↦ h0 (h ▸ Finset.mem_insert_self b T)
      have h0T : (0 : Fin (n + 1)) ∉ T := fun h ↦ h0 (Finset.mem_insert_of_mem h)
      obtain ⟨C₂, hC₂, h00, hcol0, hT⟩ := ih h0T
      let E : Matrix (Fin (n + 1)) (Fin (n + 1)) F := elemAddMul b 0 (-((A₃ * C₂) 0 b))
      have hE : IsElemProduct E :=
        isElemProduct_of_isElem (Or.inr (Or.inr ⟨b, 0, -((A₃ * C₂) 0 b), hb0, rfl⟩))
      refine ⟨C₂ * E, isElemProduct_mul hC₂ hE, ?_, ?_, ?_⟩
      · rw [← Matrix.mul_assoc, mul_elemAddMul_right (A₃ * C₂) b 0 _ hb0]
        simp [Ne.symm hb0, h00]
      · intro i hi
        rw [← Matrix.mul_assoc, mul_elemAddMul_right (A₃ * C₂) b 0 _ hb0]
        simp [Ne.symm hb0, hcol0 i hi]
      · intro j hj
        rw [← Matrix.mul_assoc, mul_elemAddMul_right (A₃ * C₂) b 0 _ hb0]
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · simp [h00]
        · have hjb : j ≠ b := fun h ↦ hb (h ▸ hjT)
          simp [hjb, hT j hjT]
  obtain ⟨C₂, hC₂, h00, hcol0, hrow0⟩ :=
    hcolClear (Finset.univ.erase 0) (Finset.notMem_erase 0 Finset.univ)
  refine ⟨B₂ * B₁ * B₀, C₀ * C₂,
    isElemProduct_mul (isElemProduct_mul hB₂ hB₁) hB₀,
    isElemProduct_mul hC₀ hC₂, ?_, ?_, ?_⟩
  · have hEq : (B₂ * B₁ * B₀) * A * (C₀ * C₂) = A₃ * C₂ := by
      simp [A₃, A₂, A₁, Matrix.mul_assoc]
    rw [hEq]; exact h00
  · intro j hj
    have hEq : (B₂ * B₁ * B₀) * A * (C₀ * C₂) = A₃ * C₂ := by
      simp [A₃, A₂, A₁, Matrix.mul_assoc]
    rw [hEq]
    exact hrow0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  · intro i hi
    have hEq : (B₂ * B₁ * B₀) * A * (C₀ * C₂) = A₃ * C₂ := by
      simp [A₃, A₂, A₁, Matrix.mul_assoc]
    rw [hEq]
    exact hcol0 i hi

private def liftMat {m : ℕ} (M : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

private lemma liftMat_one {m : ℕ} :
    liftMat (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftMat, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftMat_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) F) :
    liftMat (A * B) = liftMat A * liftMat B := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma liftMat_isElemMatrix {m : ℕ} {E : Matrix (Fin m) (Fin m) F}
    (hE : IsElemMatrix E) : IsElemMatrix (liftMat E) := by
  rcases hE with ⟨p, q, hpq, rfl⟩ | ⟨p, κ, hκ, rfl⟩ | ⟨p, q, κ, hpq, rfl⟩
  · refine Or.inl ⟨p.succ, q.succ, Fin.succ_injective _ |>.ne hpq, ?_⟩
    have hsw0 : Equiv.swap p.succ q.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero p).symm (Fin.succ_ne_zero q).symm
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [liftMat, elemSwap, rowSwap, Matrix.one_apply, hsw0]
    · simp [liftMat, elemSwap, rowSwap, Matrix.one_apply, hsw0, Ne.symm (Fin.succ_ne_zero _)]
    · simp [liftMat, elemSwap, rowSwap, Matrix.one_apply, Equiv.swap_apply_def]
      split_ifs <;> simp
    · simp only [liftMat, Fin.cases_succ, elemSwap, rowSwap, Matrix.one_apply]
      have hsw : Equiv.swap p.succ q.succ i'.succ = (Equiv.swap p q i').succ := by
        simp [Equiv.swap_apply_def]
        split_ifs <;> rfl
      rw [hsw]
      simp
  · refine Or.inr (Or.inl ⟨p.succ, κ, hκ, ?_⟩)
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [liftMat, elemScale, rowScale, Matrix.one_apply,
        Ne.symm (Fin.succ_ne_zero _)]
  · refine Or.inr (Or.inr ⟨p.succ, q.succ, κ, Fin.succ_injective _ |>.ne hpq, ?_⟩)
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [liftMat, elemAddMul, rowAddMul, Matrix.one_apply,
        Ne.symm (Fin.succ_ne_zero _)]

private lemma liftMat_isElemProduct {m : ℕ} {B : Matrix (Fin m) (Fin m) F}
    (hB : IsElemProduct B) : IsElemProduct (liftMat B) := by
  rcases hB with ⟨L, hL, rfl⟩
  induction L with
  | nil => simpa [liftMat_one] using isElemProduct_one (F := F) (m := m + 1)
  | cons E L ih =>
    rw [List.prod_cons, liftMat_mul]
    have hE := liftMat_isElemMatrix (hL E List.mem_cons_self)
    exact isElemProduct_mul (isElemProduct_of_isElem hE)
      (ih fun E' hE' ↦ hL E' (List.mem_cons_of_mem E hE'))

private lemma matrixRank_diagBlock (m n r : ℕ) (hrm : r ≤ m) (hrn : r ≤ n) :
    matrixRank (diagBlock (F := F) m n r) = r := by
  rw [matrixRank_eq_finrank_colSpace]
  let f : Fin r → (Fin m → F) := fun k ↦ Pi.single ⟨k.1, by omega⟩ 1
  have hspan : colSpace (diagBlock (F := F) m n r) = Submodule.span F (Set.range f) := by
    rw [colSpace]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.1 < r
      · refine Submodule.subset_span ⟨⟨j.1, hj⟩, ?_⟩
        ext i
        by_cases hij : i.1 = j.1
        · have hi : i = ⟨j.1, by omega⟩ := Fin.ext hij
          simp [f, diagBlock, hi, hj]
        · have hi : i ≠ ⟨j.1, by omega⟩ := fun h ↦ hij (congrArg Fin.val h)
          simp [f, diagBlock, hi, hij]
      · have hzero : (fun i : Fin m ↦ diagBlock (F := F) m n r i j) = 0 := by
          ext i
          simp only [diagBlock, Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
          intro h; omega
        change (fun i : Fin m ↦ diagBlock (F := F) m n r i j) ∈ Submodule.span F (Set.range f)
        rw [hzero]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine Submodule.subset_span ⟨⟨k.1, by omega⟩, ?_⟩
      ext i
      by_cases hik : i.1 = k.1
      · have hi : i = ⟨k.1, by omega⟩ := Fin.ext hik
        simp [f, diagBlock, hi, k.2]
      · have hi : i ≠ ⟨k.1, by omega⟩ := fun h ↦ hik (congrArg Fin.val h)
        simp [f, diagBlock, hi, hik]
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hk := congrFun hc ⟨k.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f] at hk
    have hsum : ∑ x : Fin r, c x * (Pi.single (⟨x.1, by omega⟩ : Fin m) (1 : F) : Fin m → F)
        ⟨k.1, by omega⟩ = c k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hxk
        have hne : (⟨k.1, by omega⟩ : Fin m) ≠ ⟨x.1, by omega⟩ := by
          intro h; exact hxk (Fin.ext (congrArg Fin.val h).symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hk'; exact (hk' (Finset.mem_univ k)).elim
    exact hsum ▸ hk
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma exists_elemProduct_diagBlock :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) F),
      ∃ (r : ℕ), r ≤ min m n ∧
        ∃ (B : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin n) (Fin n) F),
          IsElemProduct B ∧ IsElemProduct C ∧ B * A * C = diagBlock m n r
  | 0, n, _ =>
    ⟨0, Nat.zero_le _, 1, 1, isElemProduct_one, isElemProduct_one,
      by ext i; exact Fin.elim0 i⟩
  | m + 1, 0, _ =>
    ⟨0, Nat.zero_le _, 1, 1, isElemProduct_one, isElemProduct_one,
      by ext _ j; exact Fin.elim0 j⟩
  | m + 1, n + 1, A => by
    by_cases hA : A = 0
    · refine ⟨0, Nat.zero_le _, 1, 1, isElemProduct_one, isElemProduct_one, ?_⟩
      ext i j
      simp [hA, diagBlock]
    · obtain ⟨B₁, C₁, hB₁, hC₁, h00, hrow0, hcol0⟩ :=
        nonzero_matrix_elem_reduce_top_left A hA
      let M := B₁ * A * C₁
      let A' : Matrix (Fin m) (Fin n) F := fun i j ↦ M i.succ j.succ
      obtain ⟨r', hr', B₂, C₂, hB₂, hC₂, hEq⟩ := exists_elemProduct_diagBlock m n A'
      refine ⟨r' + 1, by omega, liftMat B₂ * B₁, C₁ * liftMat C₂,
        isElemProduct_mul (liftMat_isElemProduct hB₂) hB₁,
        isElemProduct_mul hC₁ (liftMat_isElemProduct hC₂), ?_⟩
      have hprod : (liftMat B₂ * B₁) * A * (C₁ * liftMat C₂) =
          liftMat B₂ * M * liftMat C₂ := by
        simp [M, Matrix.mul_assoc]
      rw [hprod]
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [Matrix.mul_apply, liftMat, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          mul_zero, zero_mul, Finset.sum_const_zero, add_zero, one_mul, mul_one, diagBlock]
        simpa using h00
      · simp only [Matrix.mul_apply, liftMat, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          mul_zero, zero_mul, Finset.sum_const_zero, add_zero, one_mul, diagBlock]
        have hzero : ∀ k : Fin n, M 0 k.succ = 0 := fun k ↦ hrow0 k.succ (Fin.succ_ne_zero k)
        simp [hzero]
      · simp only [Matrix.mul_apply, liftMat, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_one, diagBlock]
        have hzero : ∀ k : Fin m, M k.succ 0 = 0 := fun k ↦ hcol0 k.succ (Fin.succ_ne_zero k)
        simp [hzero]
      · have hentry :
            (liftMat B₂ * M * liftMat C₂) i'.succ j'.succ = (B₂ * A' * C₂) i' j' := by
          simp only [Matrix.mul_apply, liftMat, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
            mul_zero, zero_mul, zero_add]
          rfl
        rw [hentry, hEq]
        simp [diagBlock, Fin.val_succ]

/-- **Rank normal form**: a matrix `A` of rank `r` satisfies `r ≤ min m n` and can be transformed
by elementary row and column operations into `diag(I_r, 0)`. -/
theorem matrixRank_normal_form {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    let r := matrixRank A
    r ≤ min m n ∧
    ∃ (B : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin n) (Fin n) F),
      IsElemProduct B ∧ IsElemProduct C ∧ B * A * C = diagBlock m n r := by
  obtain ⟨r, hr, B, C, hB, hC, hEq⟩ := exists_elemProduct_diagBlock m n A
  have hr_eq : matrixRank A = r := by
    have h1 := (matrixRank_mul_isUnit A B C (isElemProduct_isUnit hB)
      (isElemProduct_isUnit hC)).2.2
    rw [h1, hEq, matrixRank_diagBlock m n r (le_trans hr (min_le_left m n))
      (le_trans hr (min_le_right m n))]
  dsimp only
  rw [hr_eq]
  exact ⟨hr, B, C, hB, hC, hEq⟩

/-- **Rank normal form, invertible matrix version**: for any `A` of rank `r`, there exist invertible
matrices `B, C` such that `B * A * C = diag(I_r, 0)`. -/
theorem exists_isUnit_mul_eq_diagBlock {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    let r := matrixRank A
    ∃ (B : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin n) (Fin n) F),
      IsUnit B ∧ IsUnit C ∧ B * A * C = diagBlock m n r := by
  obtain ⟨_, B, C, hB, hC, hEq⟩ := matrixRank_normal_form A
  exact ⟨B, C, isElemProduct_isUnit hB, isElemProduct_isUnit hC, hEq⟩

/-- **Rank of the transpose and row rank**: `rank(Aᵀ) = rank(A)` and `rank(A) = dim(Row(A))`. -/
theorem matrixRank_transpose_and_rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matrixRank Aᵀ = matrixRank A ∧ matrixRank A = Module.finrank F (rowSpace A) := by
  have hT : matrixRank Aᵀ = matrixRank A := by
    obtain ⟨hr, B, C, hB, hC, hEq⟩ := matrixRank_normal_form A
    have hBu : IsUnit B := isElemProduct_isUnit hB
    have hCu : IsUnit C := isElemProduct_isUnit hC
    have hBtu : IsUnit Bᵀ := by
      rcases hBu with ⟨u, rfl⟩
      refine ⟨⟨(u : Matrix (Fin m) (Fin m) F)ᵀ,
        ((u⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ) : _ )ᵀ, ?_, ?_⟩, rfl⟩
      · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
      · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    have hCtu : IsUnit Cᵀ := by
      rcases hCu with ⟨u, rfl⟩
      refine ⟨⟨(u : Matrix (Fin n) (Fin n) F)ᵀ,
        ((u⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : _ )ᵀ, ?_, ?_⟩, rfl⟩
      · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
      · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    have hEqT : Cᵀ * Aᵀ * Bᵀ = diagBlock n m (matrixRank A) := by
      have h1 : (B * A * C)ᵀ = (diagBlock (F := F) m n (matrixRank A))ᵀ :=
        congrArg Matrix.transpose hEq
      rw [Matrix.transpose_mul, Matrix.transpose_mul] at h1
      rw [Matrix.mul_assoc, h1]
      ext i j
      simp only [Matrix.transpose_apply, diagBlock, eq_comm]
      by_cases hij : i.1 = j.1
      · simp [hij]
      · simp [hij]
    rw [(matrixRank_mul_isUnit Aᵀ Cᵀ Bᵀ hCtu hBtu).2.2, hEqT]
    exact matrixRank_diagBlock n m (matrixRank A)
      (le_trans hr (min_le_right m n)) (le_trans hr (min_le_left m n))
  refine ⟨hT, ?_⟩
  rw [← hT, matrixRank_eq_finrank_colSpace]
  rfl

/-- **Invertible ⇔ product of elementary matrices**: a square matrix is invertible if and only if
it is a finite product of elementary matrices. -/
theorem isUnit_iff_isElemProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    IsUnit A ↔ IsElemProduct A := by
  constructor
  · intro hA
    have hrank : matrixRank A = n := by
      have h1 := (matrixRank_mul_isUnit (1 : Matrix (Fin n) (Fin n) F) A 1 hA isUnit_one).1
      rw [mul_one] at h1
      rw [← h1, show (1 : Matrix (Fin n) (Fin n) F) = diagBlock n n n by
        ext i j; simp [diagBlock, Matrix.one_apply, Fin.ext_iff, i.2]]
      exact matrixRank_diagBlock n n n le_rfl le_rfl
    obtain ⟨_, B, C, hB, hC, hEq⟩ := matrixRank_normal_form A
    rw [hrank] at hEq
    have hdiag1 : diagBlock (F := F) n n n = 1 := by
      ext i j; simp [diagBlock, Matrix.one_apply, Fin.ext_iff, i.2]
    rw [hdiag1] at hEq
    have hAeq : A = B⁻¹ * C⁻¹ := by
      have hBu := isElemProduct_isUnit hB
      have hCu := isElemProduct_isUnit hC
      calc A = 1 * A * 1 := by simp
        _ = (B⁻¹ * B) * A * (C * C⁻¹) := by
          rw [mat_inv_mul_of_isUnit hBu, mat_mul_inv_of_isUnit hCu]
        _ = B⁻¹ * (B * A * C) * C⁻¹ := by simp [Matrix.mul_assoc]
        _ = B⁻¹ * 1 * C⁻¹ := by rw [hEq]
        _ = B⁻¹ * C⁻¹ := by simp
    rw [hAeq]
    exact isElemProduct_mul (isElemProduct_inv hB) (isElemProduct_inv hC)
  · exact isElemProduct_isUnit

/-- **Solution space of a homogeneous system**: the solution set of a homogeneous system `A x = 0`
is `ker(L_A)`, a subspace of dimension `n - rank(A)`. -/
theorem homogeneous_solSet_subspace_and_finrank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    solSet A 0 = (LinearMap.ker (Matrix.mulVecLin A) : Set (Fin n → F)) ∧
    IsSubspace F (solSet A 0) ∧
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin A)) = n - matrixRank A := by
  have hker : solSet A 0 = (LinearMap.ker (Matrix.mulVecLin A) : Set (Fin n → F)) := by
    ext x; rfl
  refine ⟨hker, ⟨LinearMap.ker (Matrix.mulVecLin A), hker.symm⟩, ?_⟩
  have h := rank_nullity (Matrix.mulVecLin A)
  rw [Module.finrank_fin_fun] at h
  rw [matrixRank]
  omega

/-- **Nontrivial solutions of underdetermined homogeneous systems**: a homogeneous system with fewer
equations than unknowns (`m < n`) has a nonzero solution. -/
theorem homogeneous_nontrivial_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (hmn : m < n) :
    ∃ x : Fin n → F, x ≠ 0 ∧ A.mulVec x = 0 := by
  have hle : matrixRank A ≤ m := le_trans (matrixRank_normal_form A).1 (min_le_left m n)
  have hker : Module.finrank F (LinearMap.ker (Matrix.mulVecLin A)) = n - matrixRank A :=
    (homogeneous_solSet_subspace_and_finrank A).2.2
  have hne : LinearMap.ker (Matrix.mulVecLin A) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker
    omega
  obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hx0, hxker⟩

/-- **Structure of the solution set**: if `s₀` is a particular solution of `A x = b`, then `Sol(A,
b) = s₀ + Sol(A, 0)`. -/
theorem solSet_eq_translate_homogeneous {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) {s₀ : Fin n → F} (hs₀ : s₀ ∈ solSet A b) :
    solSet A b = {x : Fin n → F | ∃ k ∈ solSet A 0, x = s₀ + k} := by
  ext x
  simp only [solSet, Set.mem_ofPred_eq] at hs₀ ⊢
  constructor
  · intro hx
    refine ⟨x - s₀, ?_, by abel⟩
    rw [Matrix.mulVec_sub, hx, hs₀, sub_self]
  · rintro ⟨k, hk, rfl⟩
    rw [Matrix.mulVec_add, hs₀, hk, add_zero]

/-- **Unique solvability of square systems**: for square `A`, invertibility yields the unique
solution `A⁻¹ b`, and conversely uniqueness of a solution implies `A` is invertible. -/
theorem square_solSet_unique_iff_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) :
    (IsUnit A → solSet A b = {A⁻¹.mulVec b}) ∧
    ((∃! x : Fin n → F, A.mulVec x = b) → IsUnit A) := by
  constructor
  · intro hA
    ext x
    simp only [solSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h1 := congrArg (Matrix.mulVec A⁻¹) hx
      simpa [Matrix.mulVec_mulVec, mat_inv_mul_of_isUnit hA] using h1
    · rintro rfl
      simp [Matrix.mulVec_mulVec, mat_mul_inv_of_isUnit hA]
  · rintro ⟨x₀, hx₀, huniq⟩
    have hinj : Function.Injective (Matrix.mulVecLin A) := by
      rw [injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      have hxy : A.mulVec (x₀ + y) = b := by
        rw [Matrix.mulVec_add, hx₀, show A.mulVec y = 0 from hy, add_zero]
      have heq : x₀ + y = x₀ := huniq (x₀ + y) hxy
      simpa using heq
    have hinv : IsInvertibleLinearMap (Matrix.mulVecLin A) :=
      ((tfae_inj_inv_surj_of_finrank_eq rfl (Matrix.mulVecLin A)).out 1 2).mp hinj
    have hmat : LinearMap.toMatrix (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n))
        (Matrix.mulVecLin A) = A := by
      ext i j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hmat]
    exact (isInvertible_iff_toMatrix_isUnit (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n))
      (Matrix.mulVecLin A)).1.mp hinv

/-- **Rank criterion for consistency**: `A x = b` is consistent if and only if `rank(A) = rank([A |
b])`. -/
theorem consistent_iff_matrixRank_augment {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) :
    (solSet A b).Nonempty ↔ matrixRank A = matrixRank (augmentVec A b) := by
  have hcol : colSpace (augmentVec A b) = colSpace A ⊔ Submodule.span F {b} := by
    rw [colSpace, colSpace, ← Submodule.span_union]
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · right; ext i; simp [augmentVec]
      · left; exact ⟨k, by ext i; simp [augmentVec]⟩
    · rintro (⟨k, rfl⟩ | rfl)
      · exact ⟨k.castSucc, by ext i; simp [augmentVec]⟩
      · exact ⟨Fin.last n, by ext i; simp [augmentVec]⟩
  have hle : colSpace A ≤ colSpace (augmentVec A b) := hcol ▸ le_sup_left
  rw [matrixRank_eq_finrank_colSpace, matrixRank_eq_finrank_colSpace]
  constructor
  · rintro ⟨x, hx⟩
    have hb : b ∈ colSpace A := by
      rw [← range_mulVecLin_eq_colSpace]
      exact ⟨x, hx⟩
    have heq : colSpace (augmentVec A b) = colSpace A := by
      rw [hcol, sup_eq_left, Submodule.span_singleton_le_iff_mem]
      exact hb
    rw [heq]
  · intro hrank
    have heq : colSpace A = colSpace (augmentVec A b) :=
      Submodule.eq_of_le_of_finrank_eq hle hrank
    have hb : b ∈ colSpace A := by
      rw [heq, hcol]
      exact (le_sup_right : Submodule.span F {b} ≤ _)
        (Submodule.subset_span (Set.mem_singleton b))
    rw [← range_mulVecLin_eq_colSpace] at hb
    exact hb

/-- **Equivalent systems, invertible multiplier**: left-multiplying a linear system by an invertible
matrix preserves its solution set. -/
theorem solSet_eq_of_isUnit_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (C : Matrix (Fin m) (Fin m) F) (hC : IsUnit C) :
    solSet A b = solSet (C * A) (C.mulVec b) := by
  ext x
  simp only [solSet, Set.mem_ofPred_eq, ← Matrix.mulVec_mulVec]
  constructor
  · intro hx; rw [hx]
  · intro hx
    have h1 := congrArg (Matrix.mulVec C⁻¹) hx
    simpa [← Matrix.mul_assoc, Matrix.mulVec_mulVec, mat_inv_mul_of_isUnit hC] using h1

/-- **Equivalent systems, elementary row operations**: applying finitely many elementary row
operations to `[A | b]` produces an equivalent linear system. -/
theorem solSet_eq_of_elemProduct_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (C : Matrix (Fin m) (Fin m) F) (hC : IsElemProduct C) :
    solSet A b = solSet (C * A) (C.mulVec b) :=
  solSet_eq_of_isUnit_mul A b C (isElemProduct_isUnit hC)

/-- **General solution from reduced row echelon form**: if `[A | b]` is in RREF with all `m` rows
nonzero and `rank(A) = rank([A | b])`, then `rank(A) = m`, the homogeneous parameter vectors form a
basis of `ker(L_A)`, and `s₀` may be replaced by any solution `t₀`. -/
theorem rref_consistent_rank_and_basis {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (hrref : IsRREF (augmentVec A b))
    (hnonzero : ∀ i : Fin m, augmentVec A b i ≠ 0)
    (hcons : matrixRank A = matrixRank (augmentVec A b)) :
    matrixRank A = m ∧
    ∀ (s₀ : Fin n → F) (u : Fin (n - m) → (Fin n → F)),
      solSet A b = {x | ∃ κ : Fin (n - m) → F, x = s₀ + ∑ j, κ j • u j} →
        LinearIndependent F u ∧
        Submodule.span F (Set.range u) = LinearMap.ker (Matrix.mulVecLin A) ∧
        ∀ t₀ ∈ solSet A b,
          solSet A b = {x | ∃ κ : Fin (n - m) → F, x = t₀ + ∑ j, κ j • u j} := by
  let M := augmentVec A b
  have hrow_li : LinearIndependent F (fun i : Fin m ↦ (M i : Fin (n + 1) → F)) := by
    choose p hp1 _ hpcol _ using fun i ↦ hrref.2 i (hnonzero i)
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hk := congrFun hc (p k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    rw [Finset.sum_eq_single k] at hk
    · simpa [M, hp1 k] using hk
    · intro i _ hik
      simp [M, hpcol k i hik]
    · intro hk'; exact (hk' (Finset.mem_univ k)).elim
  have hrankM : matrixRank M = m := by
    rw [(matrixRank_transpose_and_rowSpace M).2, rowSpace]
    simpa using (finrank_span_eq_card hrow_li).trans (Fintype.card_fin m)
  have hrankA : matrixRank A = m := hcons.trans hrankM
  refine ⟨hrankA, fun s₀ u hsol ↦ ?_⟩
  have hs₀ : s₀ ∈ solSet A b := by
    rw [hsol]
    exact ⟨0, by simp⟩
  have hspan_ker : Submodule.span F (Set.range u) = LinearMap.ker (Matrix.mulVecLin A) := by
    ext k
    rw [Submodule.mem_span_range_iff_exists_fun]
    have htrans := solSet_eq_translate_homogeneous A b hs₀
    have hmem : s₀ + k ∈ solSet A b ↔ k ∈ LinearMap.ker (Matrix.mulVecLin A) := by
      rw [htrans]
      constructor
      · rintro ⟨k', hk', heq⟩
        have : k = k' := add_left_cancel heq
        exact this ▸ hk'
      · intro hk
        exact ⟨k, hk, rfl⟩
    rw [← hmem, hsol]
    simp only [Set.mem_ofPred_eq, add_right_inj]
    exact ⟨fun ⟨κ, hκ⟩ ↦ ⟨κ, hκ.symm⟩, fun ⟨κ, hκ⟩ ↦ ⟨κ, hκ.symm⟩⟩
  have hli : LinearIndependent F u := by
    let K := LinearMap.ker (Matrix.mulVecLin A)
    have hdimK : Module.finrank F K = n - m := by
      rw [(homogeneous_solSet_subspace_and_finrank A).2.2, hrankA]
    let uK : Fin (n - m) → K := fun j ↦
      ⟨u j, by dsimp only [K]; rw [← hspan_ker]; exact Submodule.subset_span ⟨j, rfl⟩⟩
    have hspanK : ⊤ ≤ Submodule.span F (Set.range uK) := by
      intro x _
      have hx : x.1 ∈ Submodule.span F (Set.range u) := hspan_ker ▸ x.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, Subtype.ext (by simpa [uK] using hc)⟩
    have hliK : LinearIndependent F uK :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspanK
        (by rw [Fintype.card_fin, hdimK])
    exact hliK.map' K.subtype (Submodule.ker_subtype K)
  refine ⟨hli, hspan_ker, fun t₀ ht₀ ↦ ?_⟩
  rw [solSet_eq_translate_homogeneous A b ht₀]
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k ∈ Submodule.span F (Set.range u) := hspan_ker ▸ hk
    obtain ⟨κ, hκ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hk'
    exact ⟨κ, by rw [hκ]⟩
  · rintro ⟨κ, rfl⟩
    have hk : (∑ j, κ j • u j) ∈ LinearMap.ker (Matrix.mulVecLin A) := by
      rw [← hspan_ker, Submodule.mem_span_range_iff_exists_fun]
      exact ⟨κ, rfl⟩
    exact ⟨∑ j, κ j • u j, hk, rfl⟩

/-- **Row operations preserve column relations**: elementary row operations preserve all linear
dependence relations among the columns of a matrix. -/
theorem elemRowOps_preserve_col_relations {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F)
    (C : Matrix (Fin m) (Fin m) F) (hC : IsElemProduct C) (hB : B = C * A) :
    ∀ α : Fin n → F,
      (∑ j : Fin n, α j • fun i : Fin m ↦ A i j) = 0 ↔
      (∑ j : Fin n, α j • fun i : Fin m ↦ B i j) = 0 := by
  intro α
  have hmul : ∀ M : Matrix (Fin m) (Fin n) F,
      (∑ j : Fin n, α j • fun i : Fin m ↦ M i j) = M.mulVec α := by
    intro M
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul A, hmul B, hB]
  have hsol := solSet_eq_of_elemProduct_mul A 0 C hC
  have hmem := Set.ext_iff.mp hsol α
  simpa [solSet] using hmem

end Chapter6

/-! ## Chapter 7: Determinants -/

section Chapter7

variable {F : Type*} [Field F]

/-- Cyclically permute the first `q` rows of `A` (`1 ≤ q ≤ n`): rows become
`(r_2, ..., r_q, r_1, r_{q+1}, ..., r_n)`. -/
def cyclicPermRows {n : ℕ} (q : ℕ) (hqn : q ≤ n)
    (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  fun i j ↦
    if h : i.1 + 1 < q then A ⟨i.1 + 1, by omega⟩ j
    else if i.1 + 1 = q then A ⟨0, by omega⟩ j
    else A i j

/-- Cyclically permute the first `q` columns of `A` (`1 ≤ q ≤ n`). -/
def cyclicPermCols {n : ℕ} (q : ℕ) (hqn : q ≤ n)
    (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  (cyclicPermRows q hqn Aᵀ)ᵀ

/-- **Determinant of a triangular matrix**: the determinant of an upper-triangular matrix is the
product of its diagonal entries; in particular `det(I_n) = 1`. -/
theorem det_upperTriangular {n : ℕ} (T : Matrix (Fin n) (Fin n) F)
    (hT : ∀ i j : Fin n, j < i → T i j = 0) :
    T.det = ∏ i : Fin n, T i i :=
  Matrix.det_of_isUpperTriangular (fun i j hij ↦ hT i j hij)

/-- **Row additivity of the determinant**: additivity of the determinant in a single row. -/
theorem det_row_add {n : ℕ} (A B C : Matrix (Fin n) (Fin n) F) (p : Fin n)
    (hrows : ∀ i : Fin n, i ≠ p → A i = B i ∧ A i = C i)
    (hp : A p = B p + C p) :
    A.det = B.det + C.det := by
  have hA : A = A.updateRow p (B p + C p) := by
    ext i j
    by_cases hi : i = p
    · subst hi; simp [hp]
    · simp [Matrix.updateRow_ne hi]
  have hB : B = A.updateRow p (B p) := by
    ext i j
    by_cases hi : i = p
    · subst hi; simp
    · simp [Matrix.updateRow_ne hi, (hrows i hi).1]
  have hC : C = A.updateRow p (C p) := by
    ext i j
    by_cases hi : i = p
    · subst hi; simp
    · simp [Matrix.updateRow_ne hi, (hrows i hi).2]
  conv_lhs => rw [hA]
  rw [Matrix.det_updateRow_add, ← hB, ← hC]

/-- **Determinant under row scaling**: multiplying a row by `κ` multiplies the determinant by `κ`.
-/
theorem det_rowScale {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p : Fin n) (κ : F) :
    (rowScale p κ A).det = κ * A.det := by
  have h : rowScale p κ A = A.updateRow p (κ • A p) := by
    ext i j
    by_cases hi : i = p
    · subst hi; simp [rowScale]
    · simp [rowScale, hi]
  rw [h, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/-- **Determinant with a zero row**: a matrix with a zero row has determinant `0`. -/
theorem det_eq_zero_of_row_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p : Fin n)
    (hp : A p = 0) :
    A.det = 0 := by
  have h : rowScale p 0 A = A := by
    ext i j
    by_cases hi : i = p
    · subst hi; simp [rowScale, hp]
    · simp [rowScale, hi]
  rw [← h, det_rowScale, zero_mul]

/-- **Determinant of `-A`**: `det(-A) = (-1)^n det(A)`. -/
theorem det_neg_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (-A).det = (-1 : F) ^ n * A.det := by
  rw [Matrix.det_neg, Fintype.card_fin]

/-- **Determinant under a row interchange**: interchanging two distinct rows negates the
determinant. -/
theorem det_rowSwap {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p q : Fin n) (hpq : p ≠ q) :
    (rowSwap p q A).det = -A.det := by
  have h : rowSwap p q A = A.submatrix (Equiv.swap p q) id := rfl
  rw [h, Matrix.det_permute, Equiv.Perm.sign_swap hpq]
  simp

/-- **Determinant with two equal rows**: a matrix with two identical rows has determinant `0`. -/
theorem det_eq_zero_of_row_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p q : Fin n)
    (hpq : p ≠ q) (hrow : A p = A q) :
    A.det = 0 :=
  Matrix.det_zero_of_row_eq hpq hrow

/-- **Determinant under row addition**: adding a scalar multiple of one row to a different row
leaves the determinant unchanged. -/
theorem det_rowAddMul {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p q : Fin n) (κ : F)
    (hpq : p ≠ q) :
    (rowAddMul p q κ A).det = A.det := by
  have h : rowAddMul p q κ A = A.updateRow q (A q + κ • A p) := by
    ext i j
    by_cases hi : i = q
    · subst hi; simp [rowAddMul]
    · simp [rowAddMul, hi]
  rw [h, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
  have hzero : (A.updateRow q (A p)).det = 0 := by
    apply det_eq_zero_of_row_eq _ p q hpq
    simp [Matrix.updateRow_ne hpq]
  rw [hzero, mul_zero, add_zero]

/-- **Determinants of elementary matrices**: determinants of elementary matrices and their left
products. The scalar `κ` may be `0`. -/
theorem det_elemMatrix_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin n) (κ : F) :
    ((elemScale p κ * A).det = κ * A.det ∧ (elemScale (F := F) p κ).det = κ) ∧
    (p ≠ q →
      (elemSwap p q * A).det = -A.det ∧ (elemSwap (F := F) p q).det = -1) ∧
    (p ≠ q →
      (elemAddMul p q κ * A).det = A.det ∧ (elemAddMul (F := F) p q κ).det = 1) := by
  refine ⟨⟨?_, ?_⟩, fun hpq ↦ ⟨?_, ?_⟩, fun hpq ↦ ⟨?_, ?_⟩⟩
  · rw [← (elemRowOp_eq_mul_elemMatrix A p q κ).2.1, det_rowScale]
  · rw [elemScale, det_rowScale, Matrix.det_one, mul_one]
  · rw [← (elemRowOp_eq_mul_elemMatrix A p q κ).1, det_rowSwap A p q hpq]
  · rw [elemSwap, det_rowSwap 1 p q hpq, Matrix.det_one]
  · rw [← (elemRowOp_eq_mul_elemMatrix A p q κ).2.2, det_rowAddMul A p q κ hpq]
  · rw [elemAddMul, det_rowAddMul 1 p q κ hpq, Matrix.det_one]

/-- **Multiplicativity of the determinant**: `det(A * B) = det(A) * det(B)`. -/
theorem det_mul_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

/-- **Determinant of the inverse**: if `S` is invertible, then `det(S⁻¹) = (det S)⁻¹`. -/
theorem det_inv_matrix {n : ℕ} (S : Matrix (Fin n) (Fin n) F) (hS : IsUnit S) :
    S⁻¹.det = S.det⁻¹ := by
  have h : S.det * S⁻¹.det = 1 := by
    rw [← Matrix.det_mul, mat_mul_inv_of_isUnit hS, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_right h

/-- **Similarity invariance of the determinant**: similar matrices have the same determinant. -/
theorem det_eq_of_similar {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) (h : MatrixSimilar A B) :
    A.det = B.det := by
  rcases h with ⟨Q, hQ, rfl⟩
  have hQ0 : Q.det ≠ 0 := by
    intro h0
    have h1 : Q.det * Q⁻¹.det = 1 := by
      rw [← Matrix.det_mul, mat_mul_inv_of_isUnit hQ, Matrix.det_one]
    simp [h0] at h1
  rw [Matrix.det_mul, Matrix.det_mul, det_inv_matrix Q hQ, mul_right_comm,
    inv_mul_cancel₀ hQ0, one_mul]

/-- **Determinant of a transposed elementary matrix**: for any elementary matrix `E`, `det(Eᵀ) =
det(E)`. -/
theorem det_elemMatrix_transpose {n : ℕ} (E : Matrix (Fin n) (Fin n) F)
    (_hE : IsElemMatrix E) :
    Eᵀ.det = E.det :=
  Matrix.det_transpose E

/-- **Determinant of the transpose**: `det(A) = det(Aᵀ)`. -/
theorem det_transpose_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A.det = Aᵀ.det :=
  (Matrix.det_transpose A).symm

/-- **Column interchange and column linearity**: interchanging two distinct columns negates the
determinant, and the determinant is linear in each column. -/
theorem det_col_swap_and_linear {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin n) (κ : F) (v w : Fin n → F) :
    (p ≠ q → (Matrix.of fun i j ↦ A i (Equiv.swap p q j)).det = -A.det) ∧
    (A.updateCol q (κ • v + w)).det =
      κ * (A.updateCol q v).det + (A.updateCol q w).det := by
  constructor
  · intro hpq
    rw [det_transpose_matrix, det_transpose_matrix A]
    have h : (Matrix.of fun i j ↦ A i (Equiv.swap p q j))ᵀ = rowSwap p q Aᵀ := by
      ext i j; rfl
    rw [h, det_rowSwap Aᵀ p q hpq]
  · rw [det_transpose_matrix, det_transpose_matrix (A.updateCol q v),
      det_transpose_matrix (A.updateCol q w)]
    have hupd : ∀ u : Fin n → F, (A.updateCol q u)ᵀ = Aᵀ.updateRow q u := by
      intro u; ext i j
      by_cases hi : i = q
      · subst hi; simp
      · simp [Matrix.updateCol_ne hi, Matrix.updateRow_ne hi]
    rw [hupd, hupd, hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]

/-- **Determinant under a cyclic permutation**: cyclically permuting the first `q` rows (or columns)
multiplies the determinant by `(-1)^(q - 1)`. -/
theorem det_cyclic_perm_rows_cols {n : ℕ} (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (A : Matrix (Fin n) (Fin n) F) :
    (cyclicPermRows q hqn A).det = (-1 : F) ^ (q - 1) * A.det ∧
    (cyclicPermCols q hqn A).det = (-1 : F) ^ (q - 1) * A.det := by
  have hrows : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) (A : Matrix (Fin n) (Fin n) F),
      (cyclicPermRows q hqn A).det = (-1 : F) ^ (q - 1) * A.det := by
    intro q
    induction q with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hkn A
      rcases k with _ | k
      · have heq : cyclicPermRows 1 hkn A = A := by
          ext i j
          simp only [cyclicPermRows]
          split_ifs with h1 h2
          · omega
          · have hi : i = ⟨0, by omega⟩ := Fin.ext (show i.1 = 0 by omega)
            rw [hi]
          · rfl
        simp [heq]
      · let p : Fin n := ⟨k, by omega⟩
        let r : Fin n := ⟨k + 1, by omega⟩
        have hpr : p ≠ r := fun h ↦ by
          have := congrArg Fin.val h; dsimp [p, r] at this; omega
        have hstep : cyclicPermRows (k + 2) hkn A =
            rowSwap p r (cyclicPermRows (k + 1) (by omega) A) := by
          ext i j
          simp only [cyclicPermRows, rowSwap, Equiv.swap_apply_def, p, r]
          by_cases h1 : i.1 = k
          · have hip : i = ⟨k, by omega⟩ := Fin.ext h1
            rw [hip]
            simp
          · by_cases h2 : i.1 = k + 1
            · have hir : i = ⟨k + 1, by omega⟩ := Fin.ext h2
              rw [hir]
              simp
            · have hip : i ≠ ⟨k, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
              have hir : i ≠ ⟨k + 1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
              simp only [hip, hir, ↓reduceIte]
              split_ifs <;> first | rfl | omega
        rw [hstep, det_rowSwap _ p r hpr, ih (by omega) (by omega) A]
        have hexp : (-1 : F) ^ (k + 1) = -((-1 : F) ^ k) := by
          rw [pow_succ, mul_neg_one]
        simp [hexp]
  refine ⟨hrows q hq1 hqn A, ?_⟩
  rw [cyclicPermCols, Matrix.det_transpose, hrows q hq1 hqn Aᵀ, Matrix.det_transpose]

/-- **Determinant with a standard basis row**: if row `p` of `A` equals `e_q`, then `det(A) =
(-1)^(p + q) det(Â_{pq})`. -/
theorem det_of_row_single {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p q : Fin (n + 1)) (hp : A p = Pi.single q 1) :
    A.det = (-1 : F) ^ (p.1 + q.1) * (A.submatrix p.succAbove q.succAbove).det := by
  rw [Matrix.det_succ_row A p, Finset.sum_eq_single q]
  · have hpq : A p q = 1 := by rw [hp, Pi.single_eq_same]
    simp [hpq]
  · intro j _ hjq
    have hpj : A p j = 0 := by rw [hp, Pi.single_eq_of_ne hjq]
    simp [hpj]
  · intro hq'; exact (hq' (Finset.mem_univ q)).elim

/-- **Cofactor expansion along a row**: cofactor expansion of the determinant along any row `p`. -/
theorem det_cofactor_expansion_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Fin (n + 1)) :
    A.det =
      ∑ j : Fin (n + 1),
        (-1 : F) ^ (p.1 + j.1) * A p j * (A.submatrix p.succAbove j.succAbove).det :=
  Matrix.det_succ_row A p

/-- **Cofactor expansion along a column**: cofactor expansion of the determinant along any column
`q`. -/
theorem det_cofactor_expansion_col {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (q : Fin (n + 1)) :
    A.det =
      ∑ i : Fin (n + 1),
        (-1 : F) ^ (i.1 + q.1) * A i q * (A.submatrix i.succAbove q.succAbove).det :=
  Matrix.det_succ_column A q

/-- **Finite row additivity of the determinant**: finite additivity of the determinant in a single
row `p`. -/
theorem det_row_finset_sum {m n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (B : Fin m → Matrix (Fin n) (Fin n) F) (p : Fin n)
    (hrows : ∀ k : Fin m, ∀ i : Fin n, i ≠ p → B k i = A i)
    (hp : A p = ∑ k : Fin m, B k p) :
    A.det = ∑ k : Fin m, (B k).det := by
  have hgen : ∀ s : Finset (Fin m),
      (A.updateRow p (∑ k ∈ s, B k p)).det = ∑ k ∈ s, (A.updateRow p (B k p)).det := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact det_eq_zero_of_row_zero _ p (by simp)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add, ih]
  have hA : A = A.updateRow p (∑ k : Fin m, B k p) := by
    ext i j
    by_cases hi : i = p
    · subst hi; simp [hp]
    · simp [Matrix.updateRow_ne hi]
  have hB : ∀ k : Fin m, A.updateRow p (B k p) = B k := by
    intro k; ext i j
    by_cases hi : i = p
    · subst hi; simp
    · simp [Matrix.updateRow_ne hi, hrows k i hi]
  rw [hA, hgen Finset.univ]
  simp [hB]

/-- **Row expansion in the standard basis**: expansion of `det(A)` along row `p` in terms of
standard basis vectors. -/
theorem det_row_basis_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p : Fin n) :
    A.det = ∑ j : Fin n, A p j * (A.updateRow p (Pi.single j 1)).det := by
  have hrow : A p = ∑ j : Fin n, A p j • Pi.single j (1 : F) := by
    ext k
    simp [Pi.single_apply]
  have h := det_row_finset_sum A (fun j ↦ A.updateRow p (A p j • Pi.single j 1)) p
    (fun j i hi ↦ by simp [Matrix.updateRow_ne hi])
    (by simp only [Matrix.updateRow_self]; exact hrow)
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  exact Matrix.det_updateRow_smul A p (A p j) (Pi.single j 1)

/-- **Adjugate formula**: `A * adj(A) = det(A) • I_n`, and if `A` is invertible then
`A⁻¹ = det(A)⁻¹ • adj(A)`. -/
theorem mul_adjugate_and_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) F) ∧
    (IsUnit A → A⁻¹ = A.det⁻¹ • A.adjugate) := by
  refine ⟨Matrix.mul_adjugate A, fun hA ↦ ?_⟩
  have hdet0 : A.det ≠ 0 := by
    intro h0
    have h1 : A.det * A⁻¹.det = 1 := by
      rw [← Matrix.det_mul, mat_mul_inv_of_isUnit hA, Matrix.det_one]
    simp [h0] at h1
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet0, one_smul]

/-- **Cramer's Rule**: if `A` is invertible, the unique solution `x` to `A x = b` has coordinates
`x_j = det(A_j(b)) / det(A)`. -/
theorem cramers_rule {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (hA : IsUnit A) :
    solSet A b = {fun j ↦ (A.updateCol j b).det * A.det⁻¹} := by
  rw [(square_solSet_unique_iff_isUnit A b).1 hA]
  congr 1
  rw [(mul_adjugate_and_inv A).2 hA, Matrix.smul_mulVec]
  ext j
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← Matrix.cramer_eq_adjugate_mulVec,
    Matrix.cramer_apply]

end Chapter7

/-! ## Chapter 8: An introduction to eigenvalues and eigenvectors -/

section Chapter8

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- `x` is an eigenvector of `T` with eigenvalue `α`. -/
def IsEigenvector (T : V →ₗ[F] V) (α : F) (x : V) : Prop :=
  x ≠ 0 ∧ T x = α • x

/-- `α` is an eigenvalue of `T`. -/
def IsEigenvalue (T : V →ₗ[F] V) (α : F) : Prop :=
  ∃ x : V, IsEigenvector T α x

/-- The point spectrum (set of eigenvalues) of `T`. -/
def pointSpectrum (T : V →ₗ[F] V) : Set F :=
  {α : F | IsEigenvalue T α}

/-- The eigenspace `E(T; α) = ker(T - α I)`. -/
def eigenspace (T : V →ₗ[F] V) (α : F) : Submodule F V :=
  LinearMap.ker (T - α • LinearMap.id)

/-- The characteristic polynomial `p_A(x) = det(A - x I_n)` of a matrix `A`. -/
def charPolyMat {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Polynomial F :=
  (A.map (Polynomial.C : F →+* Polynomial F) -
    (Polynomial.X : Polynomial F) • (1 : Matrix (Fin n) (Fin n) (Polynomial F))).det

/-- The characteristic polynomial `p_T(x) = det([T]_D - x I_n)` of an operator `T` on a
finite-dimensional vector space `V`. -/
def charPolyMap [FiniteDimensional F V] (T : V →ₗ[F] V) : Polynomial F :=
  charPolyMat (LinearMap.toMatrix (Module.finBasis F V) (Module.finBasis F V) T)

/-- Geometric multiplicity `γ_T(α) = dim E(T; α)`. -/
def geomMult [FiniteDimensional F V] (T : V →ₗ[F] V) (α : F) : ℕ :=
  Module.finrank F (eigenspace T α)

/-- Algebraic multiplicity `μ_A(α)` as root multiplicity in `p_A(x)`. -/
def algMultMat {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (α : F) : ℕ :=
  (charPolyMat A).rootMultiplicity α

/-- Algebraic multiplicity `μ_T(α)` as root multiplicity in `p_T(x)`. -/
def algMultMap [FiniteDimensional F V] (T : V →ₗ[F] V) (α : F) : ℕ :=
  (charPolyMap T).rootMultiplicity α

/-- A square matrix is diagonal if all off-diagonal entries vanish. -/
def IsDiagonalMatrix {n : ℕ} (D : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, i ≠ j → D i j = 0

/-- A square matrix is diagonalisable if it is similar to a diagonal matrix. -/
def IsDiagonalisableMat {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ D : Matrix (Fin n) (Fin n) F, IsDiagonalMatrix D ∧ MatrixSimilar A D

/-- A linear operator `T` on a finite-dimensional space `V` is diagonalisable if there exists an
ordered basis `D` in which `[T]_D^D` is diagonal. -/
def IsDiagonalisableMap [FiniteDimensional F V] (T : V →ₗ[F] V) : Prop :=
  ∃ D : Module.Basis (Fin (Module.finrank F V)) F V,
    IsDiagonalMatrix (LinearMap.toMatrix D D T)

/-- **Characterizations of eigenvalues**: equivalent characterizations of `α` being an eigenvalue
of a matrix `A`. -/
theorem eigenvalue_matrix_tfae {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (α : F) :
    List.TFAE
      [ IsEigenvalue (Matrix.mulVecLin A) α,
        (A - α • (1 : Matrix (Fin n) (Fin n) F)).det = 0,
        ¬ IsUnit (A - α • (1 : Matrix (Fin n) (Fin n) F)),
        matrixRank (A - α • (1 : Matrix (Fin n) (Fin n) F)) < n ] := by
  let M : Matrix (Fin n) (Fin n) F := A - α • (1 : Matrix (Fin n) (Fin n) F)
  have hMker : ∀ x : Fin n → F, M.mulVec x = 0 ↔ A.mulVec x = α • x := by
    intro x
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  tfae_have 1 → 4 := by
    rintro ⟨x, hx0, hx⟩
    have hxker : x ∈ LinearMap.ker (Matrix.mulVecLin M) := (hMker x).mpr hx
    have hne : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hxker
      exact hx0 hxker
    have hpos : 0 < Module.finrank F (LinearMap.ker (Matrix.mulVecLin M)) :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
    have hrn := rank_nullity (Matrix.mulVecLin M)
    rw [Module.finrank_fin_fun] at hrn
    change matrixRank M < n
    rw [matrixRank]
    omega
  tfae_have 4 → 3 := by
    intro hlt hunit
    have hrank : matrixRank M = n := by
      have h1 := (matrixRank_mul_isUnit (1 : Matrix (Fin n) (Fin n) F) M 1 hunit isUnit_one).1
      rw [mul_one] at h1
      rw [← h1]
      have h1rank : matrixRank (1 : Matrix (Fin n) (Fin n) F) = n := by
        rw [matrixRank, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
          Module.finrank_fin_fun]
      exact h1rank
    have hlt' : matrixRank M < n := hlt
    omega
  tfae_have 3 → 2 := by
    intro hnu
    by_contra hdet
    apply hnu
    refine ⟨⟨M, M.det⁻¹ • M.adjugate, ?_, ?_⟩, rfl⟩
    · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  tfae_have 2 → 1 := by
    intro hdet
    by_contra hne
    have hker : LinearMap.ker (Matrix.mulVecLin M) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact hne ⟨x, hx0, (hMker x).mp hx⟩
    have hinj : Function.Injective (Matrix.mulVecLin M) :=
      (injective_iff_ker_eq_bot (Matrix.mulVecLin M)).mpr hker
    have hinv : IsInvertibleLinearMap (Matrix.mulVecLin M) :=
      ((tfae_inj_inv_surj_of_finrank_eq rfl (Matrix.mulVecLin M)).out 1 2).mp hinj
    have hmat : LinearMap.toMatrix (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n))
        (Matrix.mulVecLin M) = M := by
      ext i j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hunit : IsUnit M := by
      rw [← hmat]
      exact (isInvertible_iff_toMatrix_isUnit (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n))
        (Matrix.mulVecLin M)).1.mp hinv
    have h1 : M.det * M⁻¹.det = 1 := by
      rw [← Matrix.det_mul, mat_mul_inv_of_isUnit hunit, Matrix.det_one]
    simp [M, hdet] at h1
  tfae_finish

private lemma natDegree_zsmul_units_le (u : ℤˣ) (p : Polynomial F) :
    (u • p).natDegree ≤ p.natDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

/-- **Degree bound for polynomial determinants**: the determinant of an `n × n` matrix of
polynomials of degree at most `1` has degree at most `n`. -/
theorem det_poly_natDegree_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial F))
    (hdeg : ∀ i j : Fin n, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ n := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun σ _ ↦ ?_⟩
  refine (natDegree_zsmul_units_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin n, (A (σ i) i).natDegree
      ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ hdeg (σ i) i
    _ = n := by simp

/-- **Degree of the characteristic polynomial**: the characteristic polynomial of an `n × n` matrix
has degree `n`. -/
theorem charPolyMat_natDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (charPolyMat A).natDegree = n := by
  let M : Matrix (Fin n) (Fin n) (Polynomial F) :=
    A.map (Polynomial.C : F →+* Polynomial F) -
      (Polynomial.X : Polynomial F) • (1 : Matrix (Fin n) (Fin n) (Polynomial F))
  change M.det.natDegree = n
  have hdiag : ∀ i : Fin n, M i i = Polynomial.C (A i i) - Polynomial.X := fun i ↦ by
    simp [M]
  have hoff : ∀ i j : Fin n, i ≠ j → M i j = Polynomial.C (A i j) := fun i j hij ↦ by
    simp [M, Matrix.one_apply_ne hij]
  have hP_deg : (∏ i : Fin n, M i i).natDegree = n := by
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin n)), M i i ≠ 0 := by
      intro i _
      rw [hdiag i]
      intro h0
      have := congrArg (fun p : Polynomial F ↦ p.coeff 1) h0
      simp [Polynomial.coeff_X] at this
    rw [Polynomial.natDegree_prod _ _ hne]
    have h1 : ∀ i : Fin n, (M i i).natDegree = 1 := by
      intro i
      rw [hdiag i, show Polynomial.C (A i i) - Polynomial.X = -(Polynomial.X - Polynomial.C (A i i))
        by ring, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    simp [h1]
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
  set Q := ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
    Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i
  rcases eq_or_ne Q 0 with hQ0 | hQne
  · rw [hQ0, add_zero, hP_deg]
  · have hQlt : Q.natDegree < n := by
      have hle : Q.natDegree < n := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        -- since Q ≠ 0, n ≥ 2 (in fact some σ ≠ 1 exists)
        have hne_erase : (Finset.univ.erase (1 : Equiv.Perm (Fin n))).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact hQne (by simp only [Q, hempty, Finset.sum_empty])
        obtain ⟨σ₀, hσ₀⟩ := hne_erase
        have hσ₀_ne : σ₀ ≠ 1 := (Finset.mem_erase.mp hσ₀).1
        have hn_pos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          exact hσ₀_ne (Subsingleton.elim _ _)
        rw [Finset.fold_max_lt]
        refine ⟨hn_pos, fun σ hσ ↦ ?_⟩
        have hσne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
        have hex : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
          by_contra hall
          push Not at hall
          exact hσne (Equiv.ext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        refine (natDegree_zsmul_units_le _ _).trans_lt ?_
        refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
        have hdeg_le : ∀ i : Fin n, (M (σ i) i).natDegree ≤ 1 := by
          intro i
          by_cases h : σ i = i
          · rw [h, hdiag i,
              show Polynomial.C (A i i) - Polynomial.X = -(Polynomial.X - Polynomial.C (A i i))
                by ring, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
          · rw [hoff _ _ h, Polynomial.natDegree_C]
            exact Nat.zero_le 1
        have hdeg0 : (M (σ i₀) i₀).natDegree = 0 := by
          rw [hoff _ _ hi₀, Polynomial.natDegree_C]
        calc ∑ i : Fin n, (M (σ i) i).natDegree
            < ∑ _i : Fin n, 1 := Finset.sum_lt_sum (fun i _ ↦ hdeg_le i)
              ⟨i₀, Finset.mem_univ i₀, by omega⟩
          _ = n := by simp
      exact hle
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (hP_deg.symm ▸ hQlt), hP_deg]

private lemma charPolyMat_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    charPolyMat A ≠ 0 := by
  rcases n with _ | n
  · change (A.map (Polynomial.C : F →+* Polynomial F) -
      (Polynomial.X : Polynomial F) • (1 : Matrix (Fin 0) (Fin 0) (Polynomial F))).det ≠ 0
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  · intro h0
    have hdeg := charPolyMat_natDegree A
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact Nat.succ_ne_zero n hdeg.symm

private lemma charPolyMat_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (α : F) :
    (charPolyMat A).eval α = (A - α • (1 : Matrix (Fin n) (Fin n) F)).det := by
  change (Polynomial.evalRingHom α)
    (A.map (Polynomial.C : F →+* Polynomial F) -
      (Polynomial.X : Polynomial F) • (1 : Matrix (Fin n) (Fin n) (Polynomial F))).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma isEigenvalue_mat_iff_isRoot {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (α : F) :
    IsEigenvalue (Matrix.mulVecLin A) α ↔ (charPolyMat A).IsRoot α := by
  rw [Polynomial.IsRoot, charPolyMat_eval]
  exact (eigenvalue_matrix_tfae A α).out 1 2

/-- **Bound on the number of eigenvalues**: an `n × n` matrix has at most `n` distinct eigenvalues.
-/
theorem card_eigenvalues_le {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (pointSpectrum (Matrix.mulVecLin A)).Finite ∧
    ∀ S : Finset F, (∀ α ∈ S, IsEigenvalue (Matrix.mulVecLin A) α) → S.card ≤ n := by
  classical
  have hne : charPolyMat A ≠ 0 := charPolyMat_ne_zero A
  have hsub : pointSpectrum (Matrix.mulVecLin A) ⊆ ((charPolyMat A).roots.toFinset : Set F) := by
    intro α hα
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact (isEigenvalue_mat_iff_isRoot A α).mp hα
  refine ⟨((charPolyMat A).roots.toFinset.finite_toSet).subset hsub, fun S hS ↦ ?_⟩
  have hSsub : S ⊆ (charPolyMat A).roots.toFinset := fun α hα ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
      ((isEigenvalue_mat_iff_isRoot A α).mp (hS α hα)))
  calc S.card
      ≤ (charPolyMat A).roots.toFinset.card := Finset.card_le_card hSsub
    _ ≤ (charPolyMat A).roots.card := Multiset.toFinset_card_le _
    _ ≤ (charPolyMat A).natDegree := Polynomial.card_roots' _
    _ = n := charPolyMat_natDegree A

/-- **Similarity invariance of the characteristic polynomial**: similar matrices have the same
characteristic polynomial. -/
theorem charPolyMat_eq_of_similar {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (h : MatrixSimilar A B) :
    charPolyMat A = charPolyMat B := by
  rcases h with ⟨Q, hQ, rfl⟩
  let f : F →+* Polynomial F := Polynomial.C
  let Qp := Q.map f
  let Qip := Q⁻¹.map f
  have hQQi : Qp * Qip = 1 := by
    rw [← Matrix.map_mul, mat_mul_inv_of_isUnit hQ, Matrix.map_one f (map_zero f) (map_one f)]
  have hQiQ : Qip * Qp = 1 := by
    rw [← Matrix.map_mul, mat_inv_mul_of_isUnit hQ, Matrix.map_one f (map_zero f) (map_one f)]
  have hconj : (Q⁻¹ * A * Q).map f -
      (Polynomial.X : Polynomial F) • (1 : Matrix (Fin n) (Fin n) (Polynomial F)) =
      Qip * (A.map f -
        (Polynomial.X : Polynomial F) • (1 : Matrix (Fin n) (Fin n) (Polynomial F))) * Qp := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.map_mul, Matrix.map_mul]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQiQ]
  change _ = ((Q⁻¹ * A * Q).map f -
    (Polynomial.X : Polynomial F) • (1 : Matrix (Fin n) (Fin n) (Polynomial F))).det
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQiQ,
    Matrix.det_one, one_mul]
  rfl

/-- **Basis independence of the characteristic polynomial**: `charPolyMat ([T]_D^D)` is independent
of the choice of ordered basis `D`. -/
theorem charPolyMat_toMatrix_independent_of_basis {n : ℕ}
    (D C : Module.Basis (Fin n) F V) (T : V →ₗ[F] V) :
    charPolyMat (LinearMap.toMatrix D D T) = charPolyMat (LinearMap.toMatrix C C T) := by
  symm
  apply charPolyMat_eq_of_similar
  exact ⟨LinearMap.toMatrix D C (LinearMap.id : V →ₗ[F] V),
    (change_of_coord_matrix D C).1,
    change_of_basis_matrix_operator D C T⟩

/-- **Geometric multiplicity ≤ algebraic multiplicity**: for any eigenvalue `α` of `T`, the
geometric multiplicity is at most the algebraic multiplicity: `γ_T(α) ≤ μ_T(α)`. -/
theorem geomMult_le_algMult [FiniteDimensional F V] (T : V →ₗ[F] V) {α : F}
    (_hα : IsEigenvalue T α) :
    geomMult T α ≤ algMultMap T α := by
  let E := eigenspace T α
  obtain ⟨Z, hsup, hinf⟩ := exists_complement_subspace E
  let k := Module.finrank F E
  let r := Module.finrank F Z
  have hkr : k + r = Module.finrank F V := by
    have h := (inf_eq_bot_iff_finrank_eq_add hsup).mp hinf
    exact h.symm
  let bE := Module.finBasis F E
  let bZ := Module.finBasis F Z
  let v : Fin k ⊕ Fin r → V := Sum.elim (fun i ↦ (bE i : V)) (fun j ↦ (bZ j : V))
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [v, Sum.elim_inl, Sum.elim_inr] at hc
    set xE : V := ∑ i : Fin k, c (Sum.inl i) • (bE i : V)
    set xZ : V := ∑ j : Fin r, c (Sum.inr j) • (bZ j : V)
    have hxE : xE ∈ E := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bE i).2
    have hxZ : xZ ∈ Z := Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bZ j).2
    have hneg : xE = -xZ := eq_neg_of_add_eq_zero_left hc
    have hxE0 : xE = 0 := by
      have hmem : xE ∈ E ⊓ Z := ⟨hxE, hneg ▸ Z.neg_mem hxZ⟩
      rwa [hinf, Submodule.mem_bot] at hmem
    have hxZ0 : xZ = 0 := by
      rw [hxE0, zero_add] at hc
      exact hc
    intro s
    rcases s with i | j
    · have h1 : (∑ i' : Fin k, c (Sum.inl i') • bE i') = 0 := by
        apply Subtype.ext
        simpa [xE] using hxE0
      exact Fintype.linearIndependent_iff.mp bE.linearIndependent _ h1 i
    · have h1 : (∑ j' : Fin r, c (Sum.inr j') • bZ j') = 0 := by
        apply Subtype.ext
        simpa [xZ] using hxZ0
      exact Fintype.linearIndependent_iff.mp bZ.linearIndependent _ h1 j
  have hv_span : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro x _
    have hx : x ∈ E ⊔ Z := hsup ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨e, he, z, hz, rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · have hsum := congrArg Subtype.val (bE.sum_repr ⟨e, he⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsum
      rw [← hsum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    · have hsum := congrArg Subtype.val (bZ.sum_repr ⟨z, hz⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsum
      rw [← hsum]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  let Dsum : Module.Basis (Fin k ⊕ Fin r) F V := Module.Basis.mk hv_li hv_span
  let eFin : Fin k ⊕ Fin r ≃ Fin (Module.finrank F V) :=
    finSumFinEquiv.trans (finCongr hkr)
  let D : Module.Basis (Fin (Module.finrank F V)) F V := Dsum.reindex eFin
  have hchar : charPolyMap T = charPolyMat (LinearMap.toMatrix D D T) :=
    charPolyMat_toMatrix_independent_of_basis (Module.finBasis F V) D T
  let Msum : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) F := LinearMap.toMatrix Dsum Dsum T
  have hdet_eq : charPolyMat (LinearMap.toMatrix D D T) =
      (Msum.map (Polynomial.C : F →+* Polynomial F) -
        (Polynomial.X : Polynomial F) • (1 : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r)
          (Polynomial F))).det := by
    have hreindex : LinearMap.toMatrix D D T = Msum.submatrix eFin.symm eFin.symm := by
      ext i j
      simp [D, Msum, LinearMap.toMatrix_apply]
    change ((LinearMap.toMatrix D D T).map (Polynomial.C : F →+* Polynomial F) -
      (Polynomial.X : Polynomial F) •
        (1 : Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F V)) (Polynomial F))).det = _
    have hsub : (LinearMap.toMatrix D D T).map (Polynomial.C : F →+* Polynomial F) -
        (Polynomial.X : Polynomial F) •
          (1 : Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F V)) (Polynomial F)) =
        (Msum.map (Polynomial.C : F →+* Polynomial F) -
          (Polynomial.X : Polynomial F) •
            (1 : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) (Polynomial F))).submatrix
          eFin.symm eFin.symm := by
      ext i j
      rw [hreindex]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : eFin.symm i ≠ eFin.symm j := eFin.symm.injective.ne hij
        simp [hij, hne]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  -- Now Msum has block upper-triangular form: Msum (Sum.inl i) (Sum.inl j) = α δ_{ij},
  -- Msum (Sum.inr i) (Sum.inl j) = 0.
  have hMcol : ∀ j : Fin k, T (Dsum (Sum.inl j)) = α • Dsum (Sum.inl j) := by
    intro j
    have hmem : Dsum (Sum.inl j) ∈ eigenspace T α := by
      simp [Dsum, v]
    rw [eigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hmem
    exact hmem
  have hM11 : ∀ i j : Fin k, Msum (Sum.inl i) (Sum.inl j) = if i = j then α else 0 := by
    intro i j
    dsimp only [Msum]
    rw [LinearMap.toMatrix_apply, hMcol j, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Dsum.repr_self, Finsupp.single_apply]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hM21 : ∀ i : Fin r, ∀ j : Fin k, Msum (Sum.inr i) (Sum.inl j) = 0 := by
    intro i j
    dsimp only [Msum]
    rw [LinearMap.toMatrix_apply, hMcol j, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Dsum.repr_self, Finsupp.single_apply]
    simp
  let Psum : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) (Polynomial F) :=
    Msum.map (Polynomial.C : F →+* Polynomial F) -
      (Polynomial.X : Polynomial F) •
        (1 : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) (Polynomial F))
  let A11 : Matrix (Fin k) (Fin k) (Polynomial F) :=
    (Polynomial.C α - Polynomial.X) • (1 : Matrix (Fin k) (Fin k) (Polynomial F))
  let A12 : Matrix (Fin k) (Fin r) (Polynomial F) := fun i j ↦ Psum (Sum.inl i) (Sum.inr j)
  let A22 : Matrix (Fin r) (Fin r) (Polynomial F) := fun i j ↦ Psum (Sum.inr i) (Sum.inr j)
  have hblocks : Psum = Matrix.fromBlocks A11 A12 0 A22 := by
    ext s t
    rcases s with i | i <;> rcases t with j | j
    · by_cases hij : i = j
      · subst hij; simp [Psum, A11, hM11]
      · simp [Psum, A11, hM11, hij]
    · simp [Matrix.fromBlocks, A12]
    · simp [Psum, hM21]
    · simp [Matrix.fromBlocks, A22]
  have hdet_prod : charPolyMap T = (Polynomial.C α - Polynomial.X) ^ k * A22.det := by
    rw [hchar, hdet_eq]
    change Psum.det = _
    rw [hblocks, Matrix.det_fromBlocks_zero₂₁]
    congr 1
    simp [A11, Fintype.card_fin]
  have hdvd : (Polynomial.X - Polynomial.C α) ^ k ∣ charPolyMap T := by
    rw [hdet_prod]
    refine ⟨(-1 : Polynomial F) ^ k * A22.det, ?_⟩
    rw [← mul_assoc, ← mul_pow]
    congr 2
    ring
  have hne : charPolyMap T ≠ 0 := charPolyMat_ne_zero _
  rw [algMultMap, Polynomial.le_rootMultiplicity_iff hne]
  exact hdvd

/-- **Independence of eigenvectors for distinct eigenvalues**: eigenvectors corresponding to
distinct eigenvalues are linearly independent. -/
theorem eigenvectors_distinct_eigenvalues_linIndep (T : V →ₗ[F] V) {α β : F} {x y : V}
    (hαβ : α ≠ β) (hx : IsEigenvector T α x) (hy : IsEigenvector T β y) :
    LinearIndependent F ![x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hT := congrArg T hc
  rw [map_add, map_smul, map_smul, hx.2, hy.2, map_zero] at hT
  have hsub : (c 1 * (β - α)) • y = 0 := by
    calc (c 1 * (β - α)) • y
        = (c 0 • (α • x) + c 1 • (β • y)) - α • (c 0 • x + c 1 • y) := by
            rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm α (c 0),
              mul_comm α (c 1), mul_sub, sub_smul]
            abel
      _ = 0 - α • 0 := by rw [hT, hc]
      _ = 0 := by simp
  have hc1 : c 1 = 0 := by
    rcases smul_eq_zero.mp hsub with h | h
    · rcases mul_eq_zero.mp h with hc1 | hba
      · exact hc1
      · exact (hαβ (sub_eq_zero.mp hba).symm).elim
    · exact (hy.1 h).elim
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hx.1
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- **Diagonalisable ⇔ basis of eigenvectors**: `T` is diagonalisable if and only if `V` has an
ordered basis consisting of eigenvectors of `T`. -/
theorem isDiagonalisableMap_iff_basis_of_eigenvectors [FiniteDimensional F V] (T : V →ₗ[F] V) :
    IsDiagonalisableMap T ↔
      ∃ D : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ i, ∃ α : F, IsEigenvector T α (D i) := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D, fun j ↦ ⟨LinearMap.toMatrix D D T j j, D.ne_zero j, ?_⟩⟩
    have hsum := D.sum_repr (T (D j))
    rw [← hsum, Finset.sum_eq_single j]
    · rw [LinearMap.toMatrix_apply]
    · intro i _ hij
      have h0 : D.repr (T (D j)) i = 0 := by
        simpa [LinearMap.toMatrix_apply] using hD i j hij
      simp [h0]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · rintro ⟨D, hD⟩
    refine ⟨D, fun i j hij ↦ ?_⟩
    obtain ⟨α, _, hT⟩ := hD j
    rw [LinearMap.toMatrix_apply, hT, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      D.repr_self, Finsupp.single_apply]
    simp [hij.symm]

private lemma eigenspace_sum_eq_zero (T : V →ₗ[F] V) :
    ∀ (S : Finset F) (v : F → V),
      (∀ α ∈ S, v α ∈ eigenspace T α) →
      (∑ α ∈ S, v α = 0) →
      ∀ α ∈ S, v α = 0 := by
  classical
  intro S
  induction S using Finset.induction with
  | empty => intro _ _ _ α hα; exact (Finset.notMem_empty α hα).elim
  | @insert a S ha ih =>
    intro v hv hsum
    have hT : ∀ α ∈ insert a S, T (v α) = α • v α := fun α hα ↦ by
      have h0 := hv α hα
      rw [eigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero] at h0
      exact h0
    have hsum_ins : v a + ∑ α ∈ S, v α = 0 := by
      rwa [Finset.sum_insert ha] at hsum
    have hred : ∑ α ∈ S, (α - a) • v α = 0 := by
      have h1 := congrArg (fun x ↦ T x - a • x) hsum_ins
      rw [map_add, map_sum, smul_add, Finset.smul_sum, map_zero, smul_zero, sub_self,
        hT a (Finset.mem_insert_self a S)] at h1
      have h2 : ∑ α ∈ S, T (v α) = ∑ α ∈ S, α • v α :=
        Finset.sum_congr rfl fun α hα ↦ hT α (Finset.mem_insert_of_mem hα)
      rw [h2] at h1
      have h3 : (a • v a + ∑ α ∈ S, α • v α) - (a • v a + ∑ α ∈ S, a • v α) =
          ∑ α ∈ S, (α - a) • v α := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun α _ ↦ (sub_smul α a (v α)).symm
      rw [← h3]
      exact h1
    have hS0 : ∀ α ∈ S, (α - a) • v α = 0 := by
      apply ih (fun α ↦ (α - a) • v α)
      · intro α hα
        exact Submodule.smul_mem _ _ (hv α (Finset.mem_insert_of_mem hα))
      · exact hred
    have hvS : ∀ α ∈ S, v α = 0 := fun α hα ↦ by
      have hne : α - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (h ▸ hα)
      exact (smul_eq_zero.mp (hS0 α hα)).resolve_left hne
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hαS
    · have h0 : ∑ β ∈ S, v β = 0 := Finset.sum_eq_zero hvS
      simpa [h0] using hsum_ins
    · exact hvS α hαS

private lemma isEigenvalue_iff_isRoot_charPolyMap [FiniteDimensional F V]
    (T : V →ₗ[F] V) (α : F) :
    IsEigenvalue T α ↔ (charPolyMap T).IsRoot α := by
  let D := Module.finBasis F V
  let A := LinearMap.toMatrix D D T
  rw [charPolyMap, ← isEigenvalue_mat_iff_isRoot A α]
  constructor
  · rintro ⟨x, hx0, hx⟩
    refine ⟨D.equivFun x, fun h0 ↦ hx0 (D.equivFun.injective (by simpa using h0)), ?_⟩
    ext i
    have h := congrFun (repr_apply_eq_mulVec D D T x) i
    simpa [A, hx] using h.symm
  · rintro ⟨v, hv0, hv⟩
    refine ⟨D.equivFun.symm v, fun h0 ↦ hv0 ?_, ?_⟩
    · have h1 := congrArg D.equivFun h0
      rw [D.equivFun.apply_symm_apply, map_zero] at h1
      exact h1
    · apply D.equivFun.injective
      ext i
      have h := congrFun (repr_apply_eq_mulVec D D T (D.equivFun.symm v)) i
      have hrepr : (D.repr (D.equivFun.symm v) : Fin (Module.finrank F V) → F) = v := by
        ext j
        change D.equivFun (D.equivFun.symm v) j = v j
        rw [D.equivFun.apply_symm_apply]
      rw [hrepr] at h
      have hL : D.equivFun (T (D.equivFun.symm v)) i = (A.mulVec v) i := h
      have hR : D.equivFun (α • D.equivFun.symm v) i = α * v i := by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, D.equivFun.apply_symm_apply]
      rw [hL, hR]
      exact congrFun hv i

/-- **Diagonalisability criterion**: `T` is diagonalisable if and only if its characteristic
polynomial splits into linear factors over `F` and `γ_T(α) = μ_T(α)` for every
eigenvalue `α`. -/
theorem isDiagonalisableMap_iff_splits_and_mult_eq [FiniteDimensional F V] (T : V →ₗ[F] V) :
    IsDiagonalisableMap T ↔
      (charPolyMap T).Splits ∧
      ∀ α : F, IsEigenvalue T α → geomMult T α = algMultMap T α := by
  classical
  let n := Module.finrank F V
  constructor
  · rintro ⟨D, hD⟩
    let M := LinearMap.toMatrix D D T
    have hchar : charPolyMap T = ∏ i : Fin n, (Polynomial.C (M i i) - Polynomial.X) := by
      rw [charPolyMap, charPolyMat_toMatrix_independent_of_basis (Module.finBasis F V) D T]
      change (M.map (Polynomial.C : F →+* Polynomial F) -
        (Polynomial.X : Polynomial F) • (1 : Matrix (Fin n) (Fin n) (Polynomial F))).det = _
      have hdiag : M.map (Polynomial.C : F →+* Polynomial F) -
          (Polynomial.X : Polynomial F) • (1 : Matrix (Fin n) (Fin n) (Polynomial F)) =
          Matrix.diagonal (fun i : Fin n ↦ Polynomial.C (M i i) - Polynomial.X) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [M, hij, Matrix.one_apply_ne hij, hD i j hij]
      rw [hdiag, Matrix.det_diagonal]
    have hsplits : (charPolyMap T).Splits := by
      rw [hchar]
      apply Polynomial.Splits.prod
      intro i _
      have hlin : Polynomial.C (M i i) - Polynomial.X = -(Polynomial.X - Polynomial.C (M i i)) :=
        by ring
      rw [hlin]
      exact (Polynomial.Splits.X_sub_C (M i i)).neg
    refine ⟨hsplits, fun α _ ↦ ?_⟩
    -- Both geomMult T α and algMultMap T α equal (Finset.univ.filter (fun i ↦ M i i = α)).card
    let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ M i i = α)
    have halg : algMultMap T α = I.card := by
      rw [algMultMap, hchar]
      have hne_all : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Polynomial.C (M i i) - Polynomial.X ≠ 0 := fun i _ h0 ↦ by
        have := congrArg (fun p : Polynomial F ↦ p.coeff 1) h0
        simp [Polynomial.coeff_X] at this
      have hrm : ∀ s : Finset (Fin n),
          (∏ i ∈ s, (Polynomial.C (M i i) - Polynomial.X)).rootMultiplicity α =
          (s.filter (fun i ↦ M i i = α)).card := by
        intro s
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty]
          exact Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.filter_insert]
          have h1ne : Polynomial.C (M a a) - Polynomial.X ≠ 0 :=
            hne_all a (Finset.mem_univ a)
          have h2ne : (∏ i ∈ s, (Polynomial.C (M i i) - Polynomial.X)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne_all i (Finset.mem_univ i)
          rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1ne h2ne), ih]
          have hlin : Polynomial.C (M a a) - Polynomial.X =
              (-1 : Polynomial F) * (Polynomial.X - Polynomial.C (M a a)) := by ring
          have hrm1 : (Polynomial.C (M a a) - Polynomial.X).rootMultiplicity α =
              if M a a = α then 1 else 0 := by
            rw [hlin, Polynomial.rootMultiplicity_mul (mul_ne_zero (by simp)
              (Polynomial.X_sub_C_ne_zero _))]
            have hm1 : (-1 : Polynomial F).rootMultiplicity α = 0 :=
              Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
            rw [hm1, zero_add, Polynomial.rootMultiplicity_X_sub_C]
            by_cases h : M a a = α
            · simp [h]
            · simp [h, Ne.symm h]
          rw [hrm1]
          by_cases h : M a a = α
          · simp [h, Finset.card_insert_of_notMem, ha, add_comm]
          · simp [h]
      exact hrm Finset.univ
    have hgeom : geomMult T α = I.card := by
      have hTD : ∀ i : Fin n, T (D i) = M i i • D i := fun j ↦ by
        have hsum := D.sum_repr (T (D j))
        rw [← hsum, Finset.sum_eq_single j]
        · dsimp only [M]; rw [LinearMap.toMatrix_apply]
        · intro i _ hij
          have h0 : D.repr (T (D j)) i = 0 := by
            simpa [M, LinearMap.toMatrix_apply] using hD i j hij
          simp [h0]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have heig_eq : eigenspace T α = Submodule.span F (Set.range (fun i : I ↦ D i.1)) := by
        ext x
        constructor
        · intro hx
          have hTx : T x = α • x := sub_eq_zero.mp hx
          have hcoeff : ∀ i : Fin n, M i i ≠ α → D.repr x i = 0 := by
            intro i hi
            have h1 := congrArg (fun v ↦ D.repr v i) hTx
            have hTx_sum : T x = ∑ j : Fin n, (D.repr x j * M j j) • D j := by
              conv_lhs => rw [← D.sum_repr x]
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, hTD j, smul_smul]
            rw [hTx_sum, map_sum, map_smul] at h1
            simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
              Pi.smul_apply, smul_eq_mul, D.repr_self, Finsupp.single_apply, mul_ite, mul_one,
              mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
            have h2 : D.repr x i * (M i i - α) = 0 := by
              rw [mul_sub, sub_eq_zero, mul_comm (D.repr x i) α]
              exact h1
            exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hi)
          rw [← D.sum_repr x]
          have hsum_I : ∑ i : Fin n, D.repr x i • D i = ∑ i ∈ I, D.repr x i • D i := by
            symm
            apply Finset.sum_subset (Finset.subset_univ I)
            intro i _ hiI
            have hne : M i i ≠ α := by simpa [I] using hiI
            simp [hcoeff i hne]
          rw [hsum_I]
          exact Submodule.sum_mem _ fun i hi ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
        · intro hx
          rw [Submodule.mem_span_range_iff_exists_fun] at hx
          obtain ⟨c, rfl⟩ := hx
          refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
          have hMi : M i.1 i.1 = α := (Finset.mem_filter.mp i.2).2
          rw [eigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, hTD i.1, hMi, sub_self]
      have hli : LinearIndependent F (fun i : I ↦ D i.1) :=
        D.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [geomMult, heig_eq, finrank_span_eq_card hli, Fintype.card_coe]
    rw [hgeom, halg]
  · rintro ⟨hsplits, hmult⟩
    let S : Finset F := (charPolyMap T).roots.toFinset
    have hne : charPolyMap T ≠ 0 := charPolyMat_ne_zero _
    have hS_eig : ∀ α ∈ S, IsEigenvalue T α := fun α hα ↦
      (isEigenvalue_iff_isRoot_charPolyMap T α).mpr
        ((Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp hα))
    have hsum_alg : ∑ α ∈ S, algMultMap T α = n := by
      have h1 : ∑ α ∈ S, (charPolyMap T).rootMultiplicity α = (charPolyMap T).roots.card := by
        have hcount : ∀ α ∈ S, (charPolyMap T).rootMultiplicity α =
            Multiset.count α (charPolyMap T).roots := fun α _ ↦
          (Polynomial.count_roots (charPolyMap T)).symm
        rw [Finset.sum_congr rfl hcount]
        exact (Multiset.toFinset_sum_count_eq (charPolyMap T).roots)
      have hsum_eq :
          ∑ α ∈ S, algMultMap T α = ∑ α ∈ S, (charPolyMap T).rootMultiplicity α :=
        rfl
      rw [hsum_eq, h1, ← hsplits.natDegree_eq_card_roots, charPolyMap, charPolyMat_natDegree]
    have hsum_geom : ∑ α ∈ S, geomMult T α = n := by
      rw [← hsum_alg]
      exact Finset.sum_congr rfl fun α hα ↦ hmult α (hS_eig α hα)
    let ι := Σ α : S, Fin (geomMult T α.1)
    let f : ι → V := fun ⟨α, j⟩ ↦ (Module.finBasis F (eigenspace T α.1) j : V)
    have hf_li : LinearIndependent F f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let v : F → V := fun α ↦
        if h : α ∈ S then
          ∑ j : Fin (geomMult T α),
            c ⟨⟨α, h⟩, j⟩ • (Module.finBasis F (eigenspace T α) j : V)
        else 0
      have hv_mem : ∀ α ∈ S, v α ∈ eigenspace T α := fun α hα ↦ by
        simp only [v, hα, ↓reduceDIte]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Module.finBasis F (eigenspace T α) j).2
      have hv_sum : ∑ α ∈ S, v α = 0 := by
        have h1 : ∑ α ∈ S, v α = ∑ p : ι, c p • f p := by
          rw [Fintype.sum_sigma, ← Finset.sum_attach S v]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp [v, f, α.2]
        rw [h1]
        exact hc
      have hv0 := eigenspace_sum_eq_zero T S v hv_mem hv_sum
      rintro ⟨⟨α, hα⟩, j⟩
      have hα0 : v α = 0 := hv0 α hα
      simp only [v, hα, ↓reduceDIte] at hα0
      have hsub : ∑ j' : Fin (geomMult T α),
          c ⟨⟨α, hα⟩, j'⟩ • Module.finBasis F (eigenspace T α) j' = 0 := by
        apply Subtype.ext
        simpa using hα0
      exact Fintype.linearIndependent_iff.mp
        (Module.finBasis F (eigenspace T α)).linearIndependent _ hsub j
    have hcard : Fintype.card ι = n := by
      simp only [ι, Fintype.card_sigma, Fintype.card_fin]
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun α ↦ geomMult T α)]
      exact hsum_geom
    let eι : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let D_fun : Fin n → V := f ∘ eι.symm
    have hD_li : LinearIndependent F D_fun :=
      hf_li.comp eι.symm eι.symm.injective
    have hD_span : ⊤ ≤ Submodule.span F (Set.range D_fun) := by
      have htop := hD_li.span_eq_top_of_card_eq_finrank' (by simp [n])
      exact htop.ge
    let D : Module.Basis (Fin n) F V := Module.Basis.mk hD_li hD_span
    rw [isDiagonalisableMap_iff_basis_of_eigenvectors]
    refine ⟨D, fun i ↦ ?_⟩
    rcases h : eι.symm i with ⟨⟨α, hα⟩, j⟩
    refine ⟨α, D.ne_zero i, ?_⟩
    let x : V := (Module.finBasis F (eigenspace T α) j : V)
    have hDi : D i = x := by
      simp [D, D_fun, h, f, x]
    rw [hDi]
    have hmem : x ∈ eigenspace T α := (Module.finBasis F (eigenspace T α) j).2
    rw [eigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hmem
    exact hmem

/-- **Distinct eigenvalues imply diagonalisable**: if `T` on an `n`-dimensional space `V` has `n`
distinct eigenvalues in `F`, then `T` is diagonalisable. -/
theorem isDiagonalisableMap_of_distinct_eigenvalues [FiniteDimensional F V] (T : V →ₗ[F] V)
    (h : ∃ S : Finset F, S.card = Module.finrank F V ∧ ∀ α ∈ S, IsEigenvalue T α) :
    IsDiagonalisableMap T := by
  classical
  rcases h with ⟨S, hScard, hSeig⟩
  choose v hv using fun α : S ↦ hSeig α.1 α.2
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w : F → V := fun α ↦ if h : α ∈ S then c ⟨α, h⟩ • v ⟨α, h⟩ else 0
    have hw_mem : ∀ α ∈ S, w α ∈ eigenspace T α := fun α hα ↦ by
      simp only [w, hα, ↓reduceDIte]
      refine Submodule.smul_mem _ _ ?_
      rw [eigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, (hv ⟨α, hα⟩).2, sub_self]
    have hw_sum : ∑ α ∈ S, w α = 0 := by
      have h1 : ∑ α ∈ S, w α = ∑ α : S, c α • v α := by
        rw [← Finset.sum_attach S w]
        refine Finset.sum_congr rfl fun α _ ↦ by simp [w, α.2]
      rw [h1]
      exact hc
    have hw0 := eigenspace_sum_eq_zero T S w hw_mem hw_sum
    intro α
    have hα0 : c α • v α = 0 := by
      have := hw0 α.1 α.2
      simpa [w, α.2] using this
    exact (smul_eq_zero.mp hα0).resolve_right (hv α).1
  let eS : S ≃ Fin (Module.finrank F V) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
  let D_fun : Fin (Module.finrank F V) → V := v ∘ eS.symm
  have hD_li : LinearIndependent F D_fun := hv_li.comp eS.symm eS.symm.injective
  have hD_span : ⊤ ≤ Submodule.span F (Set.range D_fun) :=
    (hD_li.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let D : Module.Basis (Fin (Module.finrank F V)) F V := Module.Basis.mk hD_li hD_span
  rw [isDiagonalisableMap_iff_basis_of_eigenvectors]
  refine ⟨D, fun i ↦ ⟨(eS.symm i).1, ?_⟩⟩
  simpa [D, D_fun] using hv (eS.symm i)

end Chapter8

end MATH146
