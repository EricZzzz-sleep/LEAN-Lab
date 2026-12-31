import Mathlib

/-!
# MATH 146 — Linear Algebra 1

Lean 4 formalization of the theorem statements from Chapters 1–8 (and Appendices A1–A8) of
*Math 146 Notes - Linear Algebra* by Laurent W. Marcoux (University of Waterloo, April 8, 2024).

Conventions:
* Definitions from the notes are given as `def`s when Mathlib's version differs
  from the course's, otherwise Mathlib's notion is used directly.
* Each result is tagged in its docstring with its number from the notes
  (e.g. "Theorem 4.1.10" for Theorem 1.10 of Chapter 4, or "Theorem A7.6" for Appendix A7.6).
* Proofs are currently left as `sorry`.
-/

open scoped Matrix Polynomial

noncomputable section

namespace MATH146

/-! ## Chapter 1: The Axiom of Choice, posets and Zorn's Lemma -/

/-- The Axiom of Choice (Definition 1.1.5 / Theorem 1.2.14 (i)): every family of nonempty sets
indexed by a nonempty index set has a nonempty Cartesian product. -/
def AxiomOfChoice.{u} : Prop :=
  ∀ {Λ U : Type u} (X : Λ → Set U),
    Nonempty Λ → (∀ l, (X l).Nonempty) → Nonempty (∀ l, X l)

/-- Zorn's Lemma (Theorem 1.2.14 (ii)): if `(Y, ≤)` is a poset in which every chain has an
upper bound, then `Y` has a maximal element. -/
def ZornsLemma.{u} : Prop :=
  ∀ (Y : Type u) (_ : PartialOrder Y),
    (∀ C : Set Y, IsChain (· ≤ ·) C → ∃ u : Y, ∀ c ∈ C, c ≤ u) →
    ∃ m : Y, ∀ y : Y, m ≤ y → y = m

/-- The Well-Ordering Principle (Theorem 1.2.14 (iii)): every nonempty set admits a partial order
in which every nonempty subset has a minimum element. -/
def WellOrderingPrinciple.{u} : Prop :=
  ∀ (Z : Type u), Nonempty Z →
    ∃ (_ : PartialOrder Z), ∀ S : Set Z, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, m ≤ x

/-- Theorem 1.2.14 / Theorem A1.4 : the Axiom of Choice, Zorn's Lemma, and the Well-Ordering
Principle are mutually equivalent. -/
theorem ac_zorn_wellOrdering_tfae.{u} :
    List.TFAE [AxiomOfChoice.{u}, ZornsLemma.{u}, WellOrderingPrinciple.{u}] := by
  sorry

/-- Proposition A1.5 : the Axiom of Choice is equivalent to the existence of a choice function
on the collection of nonempty subsets of any nonempty set. -/
theorem ac_iff_choice_function.{u} :
    AxiomOfChoice.{u} ↔
      ∀ (X : Type u), Nonempty X →
        ∃ g : {Y : Set X // Y.Nonempty} → X, ∀ Y, g Y ∈ Y.1 := by
  sorry

/-! ## Chapter 2: Vector spaces and subspaces -/

section Chapter2

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A subset `W` of a vector space `V` over `F` is a subspace if it is the carrier of a
`Submodule F V` (Definition 2.2.2). -/
def IsSubspace (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (W : Set V) : Prop :=
  ∃ S : Submodule F V, (S : Set V) = W

/-- The coset `v + W = {v + w | w ∈ W}` of a subspace `W` (Definition 2.2.13). -/
def coset (v : V) (W : Submodule F V) : Set V :=
  {x : V | ∃ w ∈ W, x = v + w}

/-- Proposition 2.1.17 (Cancellation) : if `x + y = x + z` in a vector space, then `y = z`. -/
theorem add_left_cancel_vs {x y z : V} (h : x + y = x + z) : y = z := by
  sorry

/-- Proposition 2.1.18 (a) : the zero vector of a vector space is unique. -/
theorem zero_unique {z : V} (hz : ∀ x : V, x + z = x) : z = 0 := by
  sorry

/-- Proposition 2.1.18 (b) : the additive inverse of a vector is unique. -/
theorem neg_unique {x y : V} (h : x + y = 0) : y = -x := by
  sorry

/-- Proposition 2.1.18 (c) : `0 • x = 0` for all `x ∈ V`. -/
theorem zero_smul_vs (x : V) : (0 : F) • x = 0 := by
  sorry

/-- Proposition 2.1.18 (d) : `(-κ) • x = -(κ • x)` for all `κ ∈ F` and `x ∈ V`. -/
theorem neg_smul_vs (κ : F) (x : V) : (-κ) • x = -(κ • x) := by
  sorry

/-- Proposition 2.1.18 (e) : `κ • 0 = 0` for all `κ ∈ F`. -/
theorem smul_zero_vs (κ : F) : κ • (0 : V) = 0 := by
  sorry

/-- Proposition 2.1.18 (f) : `-(κ • x) = κ • (-x)` for all `κ ∈ F` and `x ∈ V`. -/
theorem smul_neg_vs (κ : F) (x : V) : -(κ • x) = κ • (-x) := by
  sorry

/-- Theorem 2.2.4 (The Subspace Test) : equivalent characterizations of a subspace `W ⊆ V`. -/
theorem subspace_test_tfae (W : Set V) :
    List.TFAE
      [ IsSubspace F W,
        W.Nonempty ∧
          ∀ (κ : F), ∀ w₁ ∈ W, ∀ w₂ ∈ W, κ • w₁ ∈ W ∧ w₁ + w₂ ∈ W,
        W.Nonempty ∧
          ∀ (κ : F), ∀ w₁ ∈ W, ∀ w₂ ∈ W, κ • w₁ + w₂ ∈ W ] := by
  sorry

/-- Theorem 2.2.11 : an arbitrary intersection of subspaces of `V` is a subspace of `V`. -/
theorem iInter_subspace {Λ : Type*} (W : Λ → Submodule F V) :
    IsSubspace F (⋂ l, (W l : Set V)) := by
  sorry

/-- Proposition 2.2.17 (a) : a coset `v + W` is a subspace of `V` if and only if `v ∈ W`. -/
theorem coset_isSubspace_iff (v : V) (W : Submodule F V) :
    IsSubspace F (coset v W) ↔ v ∈ W := by
  sorry

/-- Proposition 2.2.17 (b) : `x + W = y + W` if and only if `x - y ∈ W`. -/
theorem coset_eq_iff (x y : V) (W : Submodule F V) :
    coset x W = coset y W ↔ x - y ∈ W := by
  sorry

/-- Proposition 2.2.18 (a) : coset addition and scalar multiplication are well-defined. -/
theorem coset_add_smul_wellDefined {W : Submodule F V} {x₁ x₂ y₁ y₂ : V} (κ : F)
    (hx : coset x₁ W = coset x₂ W) (hy : coset y₁ W = coset y₂ W) :
    coset (x₁ + y₁) W = coset (x₂ + y₂) W ∧
    coset (κ • x₁) W = coset (κ • x₂) W := by
  sorry

/-- Proposition 2.2.18 (b) : the quotient `V ⧸ W` is a vector space over `F` whose operations
agree with coset addition and scalar multiplication via the quotient map. -/
theorem quotient_mkQ_coset_compat (W : Submodule F V) (κ : F) (x y : V) :
    Submodule.mkQ W (x + y) = Submodule.mkQ W x + Submodule.mkQ W y ∧
    Submodule.mkQ W (κ • x) = κ • Submodule.mkQ W x ∧
    (Submodule.mkQ W x = Submodule.mkQ W y ↔ coset x W = coset y W) := by
  sorry

end Chapter2

/-! ## Chapter 3: Linear spans and linear independence -/

section Chapter3

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A subset `S ⊆ V` is linearly independent over `F` (Definition 3.2.2). -/
def IsLinIndep (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Set V) : Prop :=
  LinearIndependent F ((↑) : S → V)

/-- Theorem 3.1.6 : `span S` is the smallest subspace of `V` containing `S`. -/
theorem span_smallest_subspace (S : Set V) :
    S ⊆ (Submodule.span F S : Set V) ∧
    ∀ W : Submodule F V, S ⊆ (W : Set V) → Submodule.span F S ≤ W := by
  sorry

/-- Theorem 3.2.7 : if `S` is linearly independent and `x ∉ S`, then `insert x S` is linearly
dependent if and only if `x ∈ span S`. -/
theorem not_linIndep_insert_iff_mem_span {S : Set V} {x : V}
    (hS : IsLinIndep F S) (hx : x ∉ S) :
    ¬ IsLinIndep F (insert x S) ↔ x ∈ Submodule.span F S := by
  sorry

end Chapter3

/-! ## Chapter 4: Bases and dimension -/

section Chapter4

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A (Hamel) basis of `V` is a maximal linearly independent subset of `V` (Definition 4.1.2). -/
def IsHamelBasis (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (B : Set V) : Prop :=
  IsLinIndep F B ∧ ∀ D : Set V, B ⊆ D → IsLinIndep F D → D = B

/-- Proposition 4.1.3 : `B` is a basis of `V` if and only if `B` is linearly independent and
spans `V`. -/
theorem isHamelBasis_iff_linIndep_and_span (B : Set V) :
    IsHamelBasis F B ↔ IsLinIndep F B ∧ Submodule.span F B = ⊤ := by
  sorry

/-- Theorem 4.1.6 : `B` is a basis of `V` if and only if every vector in `V` can be written
uniquely as a finite linear combination of elements of `B`. -/
theorem isHamelBasis_iff_unique_linearCombination (B : Set V) :
    IsHamelBasis F B ↔
      ∀ x : V, ∃! c : B →₀ F, Finsupp.linearCombination F ((↑) : B → V) c = x := by
  sorry

/-- Theorem 4.1.7 : every finite spanning set of `V` contains a basis of `V`. -/
theorem exists_subset_basis_of_finset_span {S : Finset V}
    (hS : Submodule.span F (S : Set V) = ⊤) :
    ∃ B : Finset V, B ⊆ S ∧ IsHamelBasis F (B : Set V) := by
  sorry

/-- Lemma 4.1.9 (a) : if `T ⊆ span S` and `S ⊆ span T`, then `span S = span T`. -/
theorem span_eq_of_subset_span {S T : Set V}
    (hTS : T ⊆ (Submodule.span F S : Set V)) (hST : S ⊆ (Submodule.span F T : Set V)) :
    Submodule.span F S = Submodule.span F T := by
  sorry

/-- Lemma 4.1.9 (b) : exchange property for spans. -/
theorem exchange_span {S₀ : Set V} {s y : V}
    (hy : y ∈ Submodule.span F (insert s S₀)) (hy0 : y ∉ Submodule.span F S₀) :
    s ∈ Submodule.span F (insert y S₀) ∧
    Submodule.span F (insert s S₀) = Submodule.span F (insert y S₀) := by
  sorry

/-- Lemma 4.1.9 (c) : exchange property with an additional subset `C`. -/
theorem exchange_span_union {S₀ C : Set V} {s y : V}
    (hy : y ∈ Submodule.span F (insert s S₀)) (hy0 : y ∉ Submodule.span F S₀) :
    Submodule.span F (insert s S₀ ∪ C) = Submodule.span F (insert y S₀ ∪ C) := by
  sorry

/-- Theorem 4.1.10 (Steinitz's Replacement Theorem) : a linearly independent set `L` inside the
span of a finite set `S` has `|L| ≤ |S|` and can replace `|L|` elements of `S` while preserving
the span. -/
theorem steinitz_replacement {S L : Finset V}
    (hL : IsLinIndep F (L : Set V))
    (hLS : (L : Set V) ⊆ (Submodule.span F (S : Set V) : Set V)) :
    L.card ≤ S.card ∧
    ∃ H : Finset V, H ⊆ S ∧ H.card = S.card - L.card ∧
      Submodule.span F (S : Set V) = Submodule.span F ((L : Set V) ∪ (H : Set V)) := by
  sorry

/-- Corollary 4.1.11 : if `V` has a finite basis of cardinality `d`, then every basis of `V` is
finite and has the same cardinality `d`. -/
theorem basis_card_eq {B : Finset V} {D : Set V}
    (hB : IsHamelBasis F (B : Set V)) (hD : IsHamelBasis F D) :
    ∃ D' : Finset V, (D' : Set V) = D ∧ D'.card = B.card := by
  sorry

/-- Corollary 4.1.14 (a) : in a finite-dimensional space `V`, every finite spanning set has size
at least `dim V`, and one of size `dim V` is a basis. -/
theorem finset_span_card_ge_finrank [FiniteDimensional F V] {S : Finset V}
    (hS : Submodule.span F (S : Set V) = ⊤) :
    Module.finrank F V ≤ S.card ∧
    (S.card = Module.finrank F V → IsHamelBasis F (S : Set V)) := by
  sorry

/-- Corollary 4.1.14 (b) : in a finite-dimensional space `V`, every finite linearly independent
set has size at most `dim V`, and one of size `dim V` is a basis. -/
theorem finset_linIndep_card_le_finrank [FiniteDimensional F V] {L : Finset V}
    (hL : IsLinIndep F (L : Set V)) :
    L.card ≤ Module.finrank F V ∧
    (L.card = Module.finrank F V → IsHamelBasis F (L : Set V)) := by
  sorry

/-- Corollary 4.1.14 (c) : in a finite-dimensional space `V`, every linearly independent subset
can be extended to a basis of `V`. -/
theorem linIndep_extend_to_basis [FiniteDimensional F V] {L : Set V}
    (hL : IsLinIndep F L) :
    ∃ B : Set V, L ⊆ B ∧ IsHamelBasis F B := by
  sorry

/-- Theorem 4.1.16 : every subspace `W` of a finite-dimensional space `V` is finite-dimensional
with `dim W ≤ dim V`, and equality forces `W = V`. -/
theorem subspace_finrank_le [FiniteDimensional F V] (W : Submodule F V) :
    FiniteDimensional F W ∧
    Module.finrank F W ≤ Module.finrank F V ∧
    (Module.finrank F W = Module.finrank F V → W = ⊤) := by
  sorry

/-- Proposition 4.1.19 (a) : the sum of two finite-dimensional subspaces is finite-dimensional. -/
theorem sup_finiteDimensional {Y Z : Submodule F V}
    [FiniteDimensional F Y] [FiniteDimensional F Z] :
    FiniteDimensional F ↥(Y ⊔ Z) := by
  sorry

/-- Proposition 4.1.19 (b) : `dim (Y + Z) + dim (Y ∩ Z) = dim Y + dim Z`. -/
theorem finrank_sup_add_finrank_inf {Y Z : Submodule F V}
    [FiniteDimensional F Y] [FiniteDimensional F Z] :
    Module.finrank F ↥(Y ⊔ Z) + Module.finrank F ↥(Y ⊓ Z) =
      Module.finrank F Y + Module.finrank F Z := by
  sorry

/-- Proposition 4.1.19 (c) : if `Y + Z = V`, then `Y ∩ Z = {0}` if and only if
`dim V = dim Y + dim Z`. -/
theorem inf_eq_bot_iff_finrank_eq_add [FiniteDimensional F V] {Y Z : Submodule F V}
    (hYZ : Y ⊔ Z = ⊤) :
    Y ⊓ Z = ⊥ ↔ Module.finrank F V = Module.finrank F Y + Module.finrank F Z := by
  sorry

/-- Proposition 4.1.20 : every subspace of a finite-dimensional space admits a complement. -/
theorem exists_complement_subspace [FiniteDimensional F V] (Y : Submodule F V) :
    ∃ Z : Submodule F V, Y ⊔ Z = ⊤ ∧ Y ⊓ Z = ⊥ := by
  sorry

/-- Theorem 4.1.22 (a) : extending a basis of `W` to a basis of `V` projects the remaining basis
vectors to a basis of `V ⧸ W`. -/
theorem quotient_basis_of_basis_extension {k r : ℕ} (W : Submodule F V)
    (b : Module.Basis (Fin (k + r)) F V)
    (hW : Submodule.span F (Set.range (fun i : Fin k ↦ b (Fin.castAdd r i))) = W) :
    LinearIndependent F (fun j : Fin r ↦ Submodule.mkQ W (b (Fin.natAdd k j))) ∧
    Submodule.span F
      (Set.range (fun j : Fin r ↦ Submodule.mkQ W (b (Fin.natAdd k j)))) = ⊤ := by
  sorry

/-- Theorem 4.1.22 (b) : `dim V = dim W + dim (V ⧸ W)` for any subspace `W` of a
finite-dimensional vector space `V`. -/
theorem finrank_eq_finrank_add_finrank_quotient [FiniteDimensional F V] (W : Submodule F V) :
    Module.finrank F V = Module.finrank F W + Module.finrank F (V ⧸ W) := by
  sorry

/-- Theorem 4.2.2 : every vector space over a field admits a Hamel basis. -/
theorem exists_hamelBasis : ∃ B : Set V, IsHamelBasis F B := by
  sorry

end Chapter4

/-! ## Chapter 5: Linear transformations and matrices -/

section Chapter5

variable {F : Type*} [Field F]
variable {V W Y Z : Type*}
variable [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Y] [Module F Y]
variable [AddCommGroup Z] [Module F Z]

/-- A linear map `T : V →ₗ[F] W` is invertible if it has a two-sided linear inverse
(Definition 5.4.2). -/
def IsInvertibleLinearMap (T : V →ₗ[F] W) : Prop :=
  ∃ R : W →ₗ[F] V, R ∘ₗ T = LinearMap.id ∧ T ∘ₗ R = LinearMap.id

/-- Two square matrices `A, B` are similar if `B = Q⁻¹ * A * Q` for some invertible `Q`
(Definition 5.5.6). -/
def MatrixSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ B = Q⁻¹ * A * Q

/-- Two linear operators `S, T : V →ₗ[F] V` are similar if `T = Q⁻¹ ∘ S ∘ Q` for some
automorphism `Q : V ≃ₗ[F] V` (Definition 5.5.6). -/
def LinearMapSimilar (S T : V →ₗ[F] V) : Prop :=
  ∃ Q : V ≃ₗ[F] V, T = Q.symm.toLinearMap ∘ₗ S ∘ₗ Q.toLinearMap

/-- Theorem 5.1.7 : the linear maps `V → W` form a subspace of the function space `V → W`. -/
theorem linearMap_subspace_of_functions :
    IsSubspace F {f : V → W | ∀ (κ : F) (x y : V), f (κ • x + y) = κ • f x + f y} := by
  sorry

/-- Proposition 5.1.12 : if `S` spans `V`, then `T(S)` spans `range T`. -/
theorem range_eq_span_image (T : V →ₗ[F] W) {S : Set V} (hS : Submodule.span F S = ⊤) :
    LinearMap.range T = Submodule.span F (T '' S) := by
  sorry

/-- Theorem 5.1.15 (The Dimension Theorem / Rank–Nullity) :
`nullity(T) + rank(T) = dim(V)`. -/
theorem rank_nullity [FiniteDimensional F V] (T : V →ₗ[F] W) :
    Module.finrank F (LinearMap.ker T) + Module.finrank F (LinearMap.range T) =
      Module.finrank F V := by
  sorry

/-- Proposition 5.1.16 : a linear map is injective if and only if its kernel is `{0}`. -/
theorem injective_iff_ker_eq_bot (T : V →ₗ[F] W) :
    Function.Injective T ↔ LinearMap.ker T = ⊥ := by
  sorry

/-- Theorem 5.1.17 : for a linear map between finite-dimensional spaces of equal dimension,
injectivity, surjectivity, and full rank are equivalent. -/
theorem tfae_injective_surjective_rank_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (hdim : Module.finrank F V = Module.finrank F W) (T : V →ₗ[F] W) :
    List.TFAE
      [ Function.Injective T,
        Function.Surjective T,
        Module.finrank F (LinearMap.range T) = Module.finrank F V ] := by
  sorry

/-- Theorem 5.1.19 : a linear map is uniquely determined by its values on a basis. -/
theorem existsUnique_linearMap_on_basis {ι : Type*} (b : Module.Basis ι F V) (w : ι → W) :
    ∃! T : V →ₗ[F] W, ∀ i, T (b i) = w i := by
  sorry

/-- Theorem 5.2.10 (a) : `[R + T]_D^C = [R]_D^C + [T]_D^C`. -/
theorem toMatrix_add {m n : ℕ} (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W)
    (R T : V →ₗ[F] W) :
    LinearMap.toMatrix D C (R + T) = LinearMap.toMatrix D C R + LinearMap.toMatrix D C T := by
  sorry

/-- Theorem 5.2.10 (b) : `[κ • T]_D^C = κ • [T]_D^C`. -/
theorem toMatrix_smul {m n : ℕ} (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W)
    (κ : F) (T : V →ₗ[F] W) :
    LinearMap.toMatrix D C (κ • T) = κ • LinearMap.toMatrix D C T := by
  sorry

/-- Theorem 5.2.10 (c) : `T ↦ [T]_D^C` is a bijection
`(V →ₗ[F] W) → Matrix (Fin m) (Fin n) F`. -/
theorem toMatrix_bijective {m n : ℕ} (D : Module.Basis (Fin n) F V)
    (C : Module.Basis (Fin m) F W) :
    Function.Bijective
      (LinearMap.toMatrix D C : (V →ₗ[F] W) → Matrix (Fin m) (Fin n) F) := by
  sorry

/-- Theorem 5.3.2 : algebraic laws for composition of linear maps. -/
theorem linearMap_comp_laws (κ : F)
    (R R₁ R₂ : V →ₗ[F] W) (S S₁ S₂ : W →ₗ[F] Y) (T : Y →ₗ[F] Z) :
    S ∘ₗ (R₁ + R₂) = S ∘ₗ R₁ + S ∘ₗ R₂ ∧
    (S₁ + S₂) ∘ₗ R = S₁ ∘ₗ R + S₂ ∘ₗ R ∧
    T ∘ₗ (S ∘ₗ R) = (T ∘ₗ S) ∘ₗ R ∧
    (LinearMap.id ∘ₗ R = R ∧ R ∘ₗ LinearMap.id = R) ∧
    (κ • (S ∘ₗ R) = (κ • S) ∘ₗ R ∧ κ • (S ∘ₗ R) = S ∘ₗ (κ • R)) := by
  sorry

/-- Section 5.3.3 : matrix representation of a composition of linear maps. -/
theorem toMatrix_comp {m n p : ℕ}
    (D : Module.Basis (Fin n) F V) (M : Module.Basis (Fin m) F W) (C : Module.Basis (Fin p) F Y)
    (R : V →ₗ[F] W) (S : W →ₗ[F] Y) :
    LinearMap.toMatrix D C (S ∘ₗ R) =
      LinearMap.toMatrix M C S * LinearMap.toMatrix D M R := by
  sorry

/-- Corollary 5.3.5 : `[S ∘ R]_D^D = [S]_D^D * [R]_D^D` for operators on `V`. -/
theorem toMatrix_comp_self {n : ℕ} (D : Module.Basis (Fin n) F V) (R S : V →ₗ[F] V) :
    LinearMap.toMatrix D D (S ∘ₗ R) =
      LinearMap.toMatrix D D S * LinearMap.toMatrix D D R := by
  sorry

/-- Theorem 5.3.11 : distributivity, scalar compatibility, identity laws for matrix multiplication,
and `[id]_D^D = 1`. -/
theorem matrix_algebra_laws {m n p : ℕ} (κ : F) (D : Module.Basis (Fin n) F V)
    (A A₁ A₂ : Matrix (Fin n) (Fin p) F) (B B₁ B₂ : Matrix (Fin m) (Fin n) F) :
    (B * (A₁ + A₂) = B * A₁ + B * A₂ ∧ (B₁ + B₂) * A = B₁ * A + B₂ * A) ∧
    (κ • (B * A) = (κ • B) * A ∧ κ • (B * A) = B * (κ • A)) ∧
    ((1 : Matrix (Fin n) (Fin n) F) * A = A ∧ A * (1 : Matrix (Fin p) (Fin p) F) = A) ∧
    LinearMap.toMatrix D D LinearMap.id = 1 := by
  sorry

/-- Theorem 5.3.12 : `[T x]_C = [T]_D^C *ᵥ [x]_D`. -/
theorem repr_apply_eq_mulVec {m n : ℕ}
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W)
    (T : V →ₗ[F] W) (x : V) :
    C.repr (T x) = (LinearMap.toMatrix D C T).mulVec (D.repr x) := by
  sorry

/-- Theorem 5.4.3 : the set-theoretic inverse of a bijective linear map is linear. -/
theorem inverse_of_bijective_is_linear (T : V →ₗ[F] W) (R : W → V)
    (hRT : R ∘ T = id) (hTR : T ∘ R = id) :
    ∀ (κ : F) (w₁ w₂ : W), R (κ • w₁ + w₂) = κ • R w₁ + R w₂ := by
  sorry

/-- Proposition 5.4.6 : isomorphic vector spaces have the same finite-dimensionality and
dimension. -/
theorem equiv_finiteDimensional_and_finrank (e : V ≃ₗ[F] W) :
    (FiniteDimensional F V ↔ FiniteDimensional F W) ∧
    (FiniteDimensional F V → Module.finrank F V = Module.finrank F W) := by
  sorry

/-- Theorem 5.4.7 : for a linear map between finite-dimensional spaces of equal dimension,
injectivity, invertibility, and surjectivity are equivalent. -/
theorem tfae_inj_inv_surj_of_finrank_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (hdim : Module.finrank F V = Module.finrank F W) (T : V →ₗ[F] W) :
    List.TFAE [Function.Injective T, IsInvertibleLinearMap T, Function.Surjective T] := by
  sorry

/-- Theorem 5.4.8 (a) : a linear map is injective if and only if it is left-invertible. -/
theorem injective_iff_left_invertible (T : V →ₗ[F] W) :
    Function.Injective T ↔ ∃ R : W →ₗ[F] V, R ∘ₗ T = LinearMap.id := by
  sorry

/-- Theorem 5.4.8 (b) : a linear map is surjective if and only if it is right-invertible. -/
theorem surjective_iff_right_invertible (T : V →ₗ[F] W) :
    Function.Surjective T ↔ ∃ R : W →ₗ[F] V, T ∘ₗ R = LinearMap.id := by
  sorry

/-- Corollary 5.4.9 : for a linear map between finite-dimensional spaces of equal dimension,
left-invertibility, invertibility, and right-invertibility are equivalent. -/
theorem tfae_left_inv_right_of_finrank_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (hdim : Module.finrank F V = Module.finrank F W) (T : V →ₗ[F] W) :
    List.TFAE
      [ ∃ R : W →ₗ[F] V, R ∘ₗ T = LinearMap.id,
        IsInvertibleLinearMap T,
        ∃ R : W →ₗ[F] V, T ∘ₗ R = LinearMap.id ] := by
  sorry

/-- Theorem 5.4.10 : composing with linear maps does not increase rank, and composing with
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
  sorry

/-- Theorem 5.4.15 : a linear map between `n`-dimensional spaces is invertible if and only if its
matrix is invertible, and `[T⁻¹]_C^D = ([T]_D^C)⁻¹`. -/
theorem isInvertible_iff_toMatrix_isUnit {n : ℕ}
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin n) F W) (T : V →ₗ[F] W) :
    (IsInvertibleLinearMap T ↔ IsUnit (LinearMap.toMatrix D C T)) ∧
    (∀ e : V ≃ₗ[F] W,
      LinearMap.toMatrix C D e.symm.toLinearMap = (LinearMap.toMatrix D C e.toLinearMap)⁻¹) := by
  sorry

/-- Theorem 5.4.19 : two vector spaces over `F` are isomorphic if and only if they have bases
of the same cardinality. -/
theorem nonempty_linearEquiv_iff_basis_equiv :
    Nonempty (V ≃ₗ[F] W) ↔
      ∃ (B₁ : Set V) (B₂ : Set W),
        IsHamelBasis F B₁ ∧ IsHamelBasis F B₂ ∧ Nonempty (B₁ ≃ B₂) := by
  sorry

/-- Corollary to Theorem 5.4.19 : every finite-dimensional vector space `V` is isomorphic to
`Fin (dim V) → F`. -/
theorem nonempty_linearEquiv_fin_fun [FiniteDimensional F V] :
    Nonempty (V ≃ₗ[F] (Fin (Module.finrank F V) → F)) := by
  sorry

/-- Theorem 5.4.21 : the standard coordinate representation `ϱ_D` associated to an ordered basis
`D` is a linear isomorphism. -/
theorem standard_representation_bijective {n : ℕ} (D : Module.Basis (Fin n) F V) :
    Function.Bijective (D.equivFun : V → (Fin n → F)) := by
  sorry

/-- Theorem 5.4.23 : `dim L(V, W) = dim W * dim V`. -/
theorem finrank_linearMap_eq_mul [FiniteDimensional F V] [FiniteDimensional F W] :
    Module.finrank F (V →ₗ[F] W) = Module.finrank F W * Module.finrank F V := by
  sorry

/-- Proposition 5.4.27 (First Isomorphism Theorem for vector spaces) : if `T : V →ₗ[F] W` is
surjective, then `V ⧸ ker T ≃ₗ[F] W` via the induced map. -/
theorem first_isomorphism_theorem (T : V →ₗ[F] W) (hT : Function.Surjective T) :
    ∃ e : (V ⧸ LinearMap.ker T) ≃ₗ[F] W,
      e.toLinearMap ∘ₗ Submodule.mkQ (LinearMap.ker T) = T := by
  sorry

/-- Theorem 5.5.2 : the change of coordinate matrix `Q = [I_V]_D^C` is invertible with
`Q⁻¹ = [I_V]_C^D`, and `[v]_C = Q *ᵥ [v]_D`. -/
theorem change_of_coord_matrix {n : ℕ} (D C : Module.Basis (Fin n) F V) :
    let Q := LinearMap.toMatrix D C (LinearMap.id : V →ₗ[F] V)
    IsUnit Q ∧
    Q⁻¹ = LinearMap.toMatrix C D (LinearMap.id : V →ₗ[F] V) ∧
    ∀ v : V, C.repr v = Q.mulVec (D.repr v) := by
  sorry

/-- Theorem 5.5.5 : change of basis formula `[T]_D^D = Q⁻¹ * [T]_C^C * Q`
where `Q = [I_V]_D^C`. -/
theorem change_of_basis_matrix_operator {n : ℕ} (D C : Module.Basis (Fin n) F V)
    (T : V →ₗ[F] V) :
    let Q := LinearMap.toMatrix D C (LinearMap.id : V →ₗ[F] V)
    LinearMap.toMatrix D D T = Q⁻¹ * LinearMap.toMatrix C C T * Q := by
  sorry

/-- Proposition A5.7 : the dual basis `D#` of an ordered basis `D` is a basis of `V#` satisfying
`γ_j(d_i) = δ_{ij}`. -/
theorem dual_basis_isHamelBasis {n : ℕ} (D : Module.Basis (Fin n) F V) :
    IsHamelBasis F (Set.range D.dualBasis) ∧
    ∀ i j : Fin n, D.dualBasis j (D i) = if i = j then 1 else 0 := by
  sorry

/-- Theorem A5.13 : the matrix of the dual map `T#` relative to the dual bases is the transpose
of the matrix of `T`. -/
theorem toMatrix_dualMap {m n : ℕ}
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W) (T : V →ₗ[F] W) :
    LinearMap.toMatrix C.dualBasis D.dualBasis T.dualMap = (LinearMap.toMatrix D C T)ᵀ := by
  sorry

end Chapter5

/-! ## Chapter 6: Matrix operations and systems of linear equations -/

section Chapter6

variable {F : Type*} [Field F]

/-- Elementary row operation Type 1: interchange rows `p` and `q` (Definition 6.1.2). -/
def rowSwap {m n : ℕ} (p q : Fin m) (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F :=
  fun i j ↦ A (Equiv.swap p q i) j

/-- Elementary row operation Type 2: multiply row `p` by `κ` (Definition 6.1.2). -/
def rowScale {m n : ℕ} (p : Fin m) (κ : F) (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F :=
  fun i j ↦ if i = p then κ * A i j else A i j

/-- Elementary row operation Type 3: add `κ` times row `p` to row `q` (Definition 6.1.2). -/
def rowAddMul {m n : ℕ} (p q : Fin m) (κ : F) (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F :=
  fun i j ↦ if i = q then A i j + κ * A p j else A i j

/-- Elementary matrix of Type 1 (row swap) (Definition 6.1.4). -/
def elemSwap {m : ℕ} (p q : Fin m) : Matrix (Fin m) (Fin m) F :=
  rowSwap p q 1

/-- Elementary matrix of Type 2 (row scaling) (Definition 6.1.4). -/
def elemScale {m : ℕ} (p : Fin m) (κ : F) : Matrix (Fin m) (Fin m) F :=
  rowScale p κ 1

/-- Elementary matrix of Type 3 (row addition) (Definition 6.1.4). -/
def elemAddMul {m : ℕ} (p q : Fin m) (κ : F) : Matrix (Fin m) (Fin m) F :=
  rowAddMul p q κ 1

/-- A square matrix is an elementary matrix if it is obtained from `I_m` by a single valid
elementary row operation (Definition 6.1.4). -/
def IsElemMatrix {m : ℕ} (E : Matrix (Fin m) (Fin m) F) : Prop :=
  (∃ p q : Fin m, p ≠ q ∧ E = elemSwap p q) ∨
  (∃ (p : Fin m) (κ : F), κ ≠ 0 ∧ E = elemScale p κ) ∨
  (∃ (p q : Fin m) (κ : F), p ≠ q ∧ E = elemAddMul p q κ)

/-- A square matrix is a finite product of elementary matrices. -/
def IsElemProduct {m : ℕ} (B : Matrix (Fin m) (Fin m) F) : Prop :=
  ∃ L : List (Matrix (Fin m) (Fin m) F), (∀ E ∈ L, IsElemMatrix E) ∧ B = L.prod

/-- The rank of a matrix `A` is `rank(L_A)` (Definition 6.2.2). -/
def matrixRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : ℕ :=
  Module.finrank F (LinearMap.range (Matrix.mulVecLin A))

/-- The column space of `A` (Definition 6.2.7). -/
def colSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin m → F) :=
  Submodule.span F (Set.range (fun j i ↦ A i j))

/-- The row space of `A` (Definition 6.2.7). -/
def rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range A)

/-- The block matrix `diag(I_r, 0)` of size `m × n` (Theorem 6.2.10). -/
def diagBlock (m n r : ℕ) : Matrix (Fin m) (Fin n) F :=
  fun i j ↦ if i.1 = j.1 ∧ i.1 < r then 1 else 0

/-- The solution set `{x | A x = b}` of a linear system (Definition 6.3.1). -/
def solSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) : Set (Fin n → F) :=
  {x : Fin n → F | A.mulVec x = b}

/-- The augmented matrix `[A | b]` (Definition 6.3.10). -/
def augmentVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) :
    Matrix (Fin m) (Fin (n + 1)) F :=
  fun i j ↦ Fin.lastCases (b i) (fun k ↦ A i k) j

/-- Reduced row echelon form (RREF) of a matrix (Definition 6.3.21). -/
def IsRREF {m k : ℕ} (M : Matrix (Fin m) (Fin k) F) : Prop :=
  (∀ i₁ i₂ : Fin m, i₁ < i₂ → M i₁ = 0 → M i₂ = 0) ∧
  ∀ i : Fin m, M i ≠ 0 →
    ∃ j : Fin k,
      M i j = 1 ∧
      (∀ j' < j, M i j' = 0) ∧
      (∀ i' : Fin m, i' ≠ i → M i' j = 0) ∧
      (∀ i' < i, ∀ j' : Fin k, M i' j' = 1 ∧ (∀ j'' < j', M i' j'' = 0) → j' < j)

/-- Theorem 6.1.6 : performing an elementary row operation on `A` equals left multiplication by
the corresponding elementary matrix. -/
theorem elemRowOp_eq_mul_elemMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (p q : Fin m) (κ : F) (hpq : p ≠ q) :
    rowSwap p q A = elemSwap p q * A ∧
    rowScale p κ A = elemScale p κ * A ∧
    rowAddMul p q κ A = elemAddMul p q κ * A := by
  sorry

/-- Theorem 6.1.8 : every elementary matrix is invertible and its inverse is an elementary matrix
of the same type. -/
theorem elemMatrix_isUnit_and_inv {m : ℕ} (p q : Fin m) (κ : F)
    (hpq : p ≠ q) (hκ : κ ≠ 0) :
    (IsUnit (elemSwap (F := F) p q) ∧ (elemSwap (F := F) p q)⁻¹ = elemSwap p q) ∧
    (IsUnit (elemScale (F := F) p κ) ∧ (elemScale (F := F) p κ)⁻¹ = elemScale p κ⁻¹) ∧
    (IsUnit (elemAddMul (F := F) p q κ) ∧
      (elemAddMul (F := F) p q κ)⁻¹ = elemAddMul p q (-κ)) ∧
    (∀ E : Matrix (Fin m) (Fin m) F, IsElemMatrix E → IsUnit E ∧ IsElemMatrix E⁻¹) := by
  sorry

/-- Theorem 6.2.3 : the rank of a linear map equals the rank of its matrix relative to any
ordered bases. -/
theorem finrank_range_eq_matrixRank {m n : ℕ} {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W) (T : V →ₗ[F] W) :
    Module.finrank F (LinearMap.range T) = matrixRank (LinearMap.toMatrix D C T) := by
  sorry

/-- Theorem 6.2.4 : `rank(A * B) ≤ min(rank(A), rank(B))`. -/
theorem matrixRank_mul_le {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin p) F) :
    matrixRank (A * B) ≤ min (matrixRank A) (matrixRank B) := by
  sorry

/-- Theorem 6.2.5 : multiplying on the left or right by invertible matrices preserves rank. -/
theorem matrixRank_mul_isUnit {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F)
    (R : Matrix (Fin m) (Fin m) F) (S : Matrix (Fin n) (Fin n) F)
    (hR : IsUnit R) (hS : IsUnit S) :
    matrixRank A = matrixRank (R * A) ∧
    matrixRank A = matrixRank (A * S) ∧
    matrixRank A = matrixRank (R * A * S) := by
  sorry

/-- Corollary 6.2.6 : elementary row and column operations preserve matrix rank. -/
theorem elemOp_preserves_matrixRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (E : Matrix (Fin m) (Fin m) F) (E' : Matrix (Fin n) (Fin n) F)
    (hE : IsElemMatrix E) (hE' : IsElemMatrix E') :
    matrixRank (E * A) = matrixRank A ∧ matrixRank (A * E') = matrixRank A := by
  sorry

/-- Theorem 6.2.8 : `rank(A) = dim(Col(A))`. -/
theorem matrixRank_eq_finrank_colSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matrixRank A = Module.finrank F (colSpace A) := by
  sorry

/-- Lemma A6.1 : any nonzero matrix can be reduced by elementary row and column operations so
that its `(0, 0)` entry is `1` and all other entries in row `0` and column `0` are `0`. -/
theorem nonzero_matrix_elem_reduce_top_left {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) F) (hA : A ≠ 0) :
    ∃ (B : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F),
      IsElemProduct B ∧ IsElemProduct C ∧
      (B * A * C) 0 0 = 1 ∧
      (∀ j : Fin (n + 1), j ≠ 0 → (B * A * C) 0 j = 0) ∧
      (∀ i : Fin (m + 1), i ≠ 0 → (B * A * C) i 0 = 0) := by
  sorry

/-- Theorem 6.2.10 / Theorem A6.2 : a matrix `A` of rank `r` satisfies `r ≤ min m n` and can be
transformed by elementary row and column operations into `diag(I_r, 0)`. -/
theorem matrixRank_normal_form {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    let r := matrixRank A
    r ≤ min m n ∧
    ∃ (B : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin n) (Fin n) F),
      IsElemProduct B ∧ IsElemProduct C ∧ B * A * C = diagBlock m n r := by
  sorry

/-- Corollary 6.2.12 : for any `A` of rank `r`, there exist invertible matrices `B, C` such that
`B * A * C = diag(I_r, 0)`. -/
theorem exists_isUnit_mul_eq_diagBlock {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    let r := matrixRank A
    ∃ (B : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin n) (Fin n) F),
      IsUnit B ∧ IsUnit C ∧ B * A * C = diagBlock m n r := by
  sorry

/-- Corollary 6.2.14 : `rank(Aᵀ) = rank(A)` and `rank(A) = dim(Row(A))`. -/
theorem matrixRank_transpose_and_rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matrixRank Aᵀ = matrixRank A ∧ matrixRank A = Module.finrank F (rowSpace A) := by
  sorry

/-- Corollary 6.2.15 : a square matrix is invertible if and only if it is a finite product of
elementary matrices. -/
theorem isUnit_iff_isElemProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    IsUnit A ↔ IsElemProduct A := by
  sorry

/-- Theorem 6.3.2 : the solution set of a homogeneous system `A x = 0` is `ker(L_A)`, a subspace
of dimension `n - rank(A)`. -/
theorem homogeneous_solSet_subspace_and_finrank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    solSet A 0 = (LinearMap.ker (Matrix.mulVecLin A) : Set (Fin n → F)) ∧
    IsSubspace F (solSet A 0) ∧
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin A)) = n - matrixRank A := by
  sorry

/-- Corollary 6.3.4 : a homogeneous system with fewer equations than unknowns (`m < n`) has a
nonzero solution. -/
theorem homogeneous_nontrivial_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (hmn : m < n) :
    ∃ x : Fin n → F, x ≠ 0 ∧ A.mulVec x = 0 := by
  sorry

/-- Theorem 6.3.5 : if `s₀` is a particular solution of `A x = b`, then
`Sol(A, b) = s₀ + Sol(A, 0)`. -/
theorem solSet_eq_translate_homogeneous {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) {s₀ : Fin n → F} (hs₀ : s₀ ∈ solSet A b) :
    solSet A b = {x : Fin n → F | ∃ k ∈ solSet A 0, x = s₀ + k} := by
  sorry

/-- Theorem 6.3.8 : for square `A`, invertibility yields the unique solution `A⁻¹ b`, and
conversely uniqueness of a solution implies `A` is invertible. -/
theorem square_solSet_unique_iff_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) :
    (IsUnit A → solSet A b = {A⁻¹.mulVec b}) ∧
    ((∃! x : Fin n → F, A.mulVec x = b) → IsUnit A) := by
  sorry

/-- Theorem 6.3.12 : `A x = b` is consistent if and only if `rank(A) = rank([A | b])`. -/
theorem consistent_iff_matrixRank_augment {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) :
    (solSet A b).Nonempty ↔ matrixRank A = matrixRank (augmentVec A b) := by
  sorry

/-- Theorem 6.3.16 : left-multiplying a linear system by an invertible matrix preserves its
solution set. -/
theorem solSet_eq_of_isUnit_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (C : Matrix (Fin m) (Fin m) F) (hC : IsUnit C) :
    solSet A b = solSet (C * A) (C.mulVec b) := by
  sorry

/-- Corollary 6.3.17 : applying finitely many elementary row operations to `[A | b]` produces an
equivalent linear system. -/
theorem solSet_eq_of_elemProduct_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (C : Matrix (Fin m) (Fin m) F) (hC : IsElemProduct C) :
    solSet A b = solSet (C * A) (C.mulVec b) := by
  sorry

/-- Theorem 6.3.24 : if `[A | b]` is in RREF with all `m` rows nonzero and
`rank(A) = rank([A | b])`, then `rank(A) = m`, the homogeneous parameter vectors form a basis
of `ker(L_A)`, and `s₀` may be replaced by any solution `t₀`. -/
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
  sorry

/-- Theorem 6.3.25 : elementary row operations preserve all linear dependence relations among
the columns of a matrix. -/
theorem elemRowOps_preserve_col_relations {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F)
    (C : Matrix (Fin m) (Fin m) F) (hC : IsElemProduct C) (hB : B = C * A) :
    ∀ α : Fin n → F,
      (∑ j : Fin n, α j • fun i : Fin m ↦ A i j) = 0 ↔
      (∑ j : Fin n, α j • fun i : Fin m ↦ B i j) = 0 := by
  sorry

end Chapter6

/-! ## Chapter 7: Determinants -/

section Chapter7

variable {F : Type*} [Field F]

/-- Cyclically permute the first `q` rows of `A` (`1 ≤ q ≤ n`): rows become
`(r_2, ..., r_q, r_1, r_{q+1}, ..., r_n)` (Proposition 7.1.19). -/
def cyclicPermRows {n : ℕ} (q : ℕ) (hqn : q ≤ n)
    (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  fun i j ↦
    if h : i.1 + 1 < q then A ⟨i.1 + 1, by omega⟩ j
    else if i.1 + 1 = q then A ⟨0, by omega⟩ j
    else A i j

/-- Cyclically permute the first `q` columns of `A` (`1 ≤ q ≤ n`) (Proposition 7.1.19). -/
def cyclicPermCols {n : ℕ} (q : ℕ) (hqn : q ≤ n)
    (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  (cyclicPermRows q hqn Aᵀ)ᵀ

/-- Exercise 7.1.6 : the determinant of an upper-triangular matrix is the product of its diagonal
entries; in particular `det(I_n) = 1`. -/
theorem det_upperTriangular {n : ℕ} (T : Matrix (Fin n) (Fin n) F)
    (hT : ∀ i j : Fin n, j < i → T i j = 0) :
    T.det = ∏ i : Fin n, T i i := by
  sorry

/-- Theorem 7.1.7 : additivity of the determinant in a single row. -/
theorem det_row_add {n : ℕ} (A B C : Matrix (Fin n) (Fin n) F) (p : Fin n)
    (hrows : ∀ i : Fin n, i ≠ p → A i = B i ∧ A i = C i)
    (hp : A p = B p + C p) :
    A.det = B.det + C.det := by
  sorry

/-- Theorem 7.1.8 (a) : multiplying a row by `κ` multiplies the determinant by `κ`. -/
theorem det_rowScale {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p : Fin n) (κ : F) :
    (rowScale p κ A).det = κ * A.det := by
  sorry

/-- Theorem 7.1.8 (b) : a matrix with a zero row has determinant `0`. -/
theorem det_eq_zero_of_row_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p : Fin n)
    (hp : A p = 0) :
    A.det = 0 := by
  sorry

/-- Corollary 7.1.9 : `det(-A) = (-1)^n det(A)`. -/
theorem det_neg_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (-A).det = (-1 : F) ^ n * A.det := by
  sorry

/-- Theorem 7.1.10 : interchanging two distinct rows negates the determinant. -/
theorem det_rowSwap {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p q : Fin n) (hpq : p ≠ q) :
    (rowSwap p q A).det = -A.det := by
  sorry

/-- Theorem 7.1.11 (a) : a matrix with two identical rows has determinant `0`. -/
theorem det_eq_zero_of_row_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p q : Fin n)
    (hpq : p ≠ q) (hrow : A p = A q) :
    A.det = 0 := by
  sorry

/-- Theorem 7.1.11 (b) : adding a scalar multiple of one row to a different row leaves the
determinant unchanged. -/
theorem det_rowAddMul {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p q : Fin n) (κ : F)
    (hpq : p ≠ q) :
    (rowAddMul p q κ A).det = A.det := by
  sorry

/-- Proposition 7.1.13 : determinants of elementary matrices and their left products. -/
theorem det_elemMatrix_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin n) (κ : F) (hpq : p ≠ q) (hκ : κ ≠ 0) :
    ((elemScale p κ * A).det = κ * A.det ∧ (elemScale (F := F) p κ).det = κ) ∧
    ((elemSwap p q * A).det = -A.det ∧ (elemSwap (F := F) p q).det = -1) ∧
    ((elemAddMul p q κ * A).det = A.det ∧ (elemAddMul (F := F) p q κ).det = 1) := by
  sorry

/-- Theorem 7.1.15 (a) : `det(A * B) = det(A) * det(B)`. -/
theorem det_mul_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    (A * B).det = A.det * B.det := by
  sorry

/-- Theorem 7.1.15 (b) : if `S` is invertible, then `det(S⁻¹) = (det S)⁻¹`. -/
theorem det_inv_matrix {n : ℕ} (S : Matrix (Fin n) (Fin n) F) (hS : IsUnit S) :
    S⁻¹.det = S.det⁻¹ := by
  sorry

/-- Theorem 7.1.15 (c) : similar matrices have the same determinant. -/
theorem det_eq_of_similar {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) (h : MatrixSimilar A B) :
    A.det = B.det := by
  sorry

/-- Exercise 7.1.16 : for any elementary matrix `E`, `det(Eᵀ) = det(E)`. -/
theorem det_elemMatrix_transpose {n : ℕ} (E : Matrix (Fin n) (Fin n) F)
    (hE : IsElemMatrix E) :
    Eᵀ.det = E.det := by
  sorry

/-- Corollary 7.1.17 : `det(A) = det(Aᵀ)`. -/
theorem det_transpose_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A.det = Aᵀ.det := by
  sorry

/-- Corollary 7.1.18 : interchanging two distinct columns negates the determinant, and the
determinant is linear in each column. -/
theorem det_col_swap_and_linear {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin n) (κ : F) (hpq : p ≠ q) (v w : Fin n → F) :
    (Matrix.of fun i j ↦ A i (Equiv.swap p q j)).det = -A.det ∧
    (A.updateCol q (κ • v + w)).det =
      κ * (A.updateCol q v).det + (A.updateCol q w).det := by
  sorry

/-- Proposition 7.1.19 : cyclically permuting the first `q` rows (or columns) multiplies the
determinant by `(-1)^(q - 1)`. -/
theorem det_cyclic_perm_rows_cols {n : ℕ} (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (A : Matrix (Fin n) (Fin n) F) :
    (cyclicPermRows q hqn A).det = (-1 : F) ^ (q - 1) * A.det ∧
    (cyclicPermCols q hqn A).det = (-1 : F) ^ (q - 1) * A.det := by
  sorry

/-- Lemma 7.1.20 : if row `p` of `A` equals `e_q`, then `det(A) = (-1)^(p + q) det(Â_{pq})`. -/
theorem det_of_row_single {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p q : Fin (n + 1)) (hp : A p = Pi.single q 1) :
    A.det = (-1 : F) ^ (p.1 + q.1) * (A.submatrix p.succAbove q.succAbove).det := by
  sorry

/-- Theorem 7.1.21 (a) : cofactor expansion of the determinant along any row `p`. -/
theorem det_cofactor_expansion_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Fin (n + 1)) :
    A.det =
      ∑ j : Fin (n + 1),
        (-1 : F) ^ (p.1 + j.1) * A p j * (A.submatrix p.succAbove j.succAbove).det := by
  sorry

/-- Theorem 7.1.21 (b) : cofactor expansion of the determinant along any column `q`. -/
theorem det_cofactor_expansion_col {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (q : Fin (n + 1)) :
    A.det =
      ∑ i : Fin (n + 1),
        (-1 : F) ^ (i.1 + q.1) * A i q * (A.submatrix i.succAbove q.succAbove).det := by
  sorry

/-- Theorem A7.1 : finite additivity of the determinant in a single row `p`. -/
theorem det_row_finset_sum {m n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (B : Fin m → Matrix (Fin n) (Fin n) F) (p : Fin n)
    (hrows : ∀ k : Fin m, ∀ i : Fin n, i ≠ p → B k i = A i)
    (hp : A p = ∑ k : Fin m, B k p) :
    A.det = ∑ k : Fin m, (B k).det := by
  sorry

/-- Corollary A7.2 : expansion of `det(A)` along row `p` in terms of standard basis vectors. -/
theorem det_row_basis_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p : Fin n) :
    A.det = ∑ j : Fin n, A p j * (A.updateRow p (Pi.single j 1)).det := by
  sorry

/-- Theorem A7.5 : `A * adj(A) = det(A) • I_n`, and if `A` is invertible then
`A⁻¹ = det(A)⁻¹ • adj(A)`. -/
theorem mul_adjugate_and_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) F) ∧
    (IsUnit A → A⁻¹ = A.det⁻¹ • A.adjugate) := by
  sorry

/-- Theorem A7.6 (Cramer's Rule) : if `A` is invertible, the unique solution `x` to `A x = b`
has coordinates `x_j = det(A_j(b)) / det(A)`. -/
theorem cramers_rule {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (hA : IsUnit A) :
    solSet A b = {fun j ↦ (A.updateCol j b).det * A.det⁻¹} := by
  sorry

end Chapter7

/-! ## Chapter 8: An introduction to eigenvalues and eigenvectors -/

section Chapter8

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- `x` is an eigenvector of `T` with eigenvalue `α` (Definition 8.1.2). -/
def IsEigenvector (T : V →ₗ[F] V) (α : F) (x : V) : Prop :=
  x ≠ 0 ∧ T x = α • x

/-- `α` is an eigenvalue of `T` (Definition 8.1.2). -/
def IsEigenvalue (T : V →ₗ[F] V) (α : F) : Prop :=
  ∃ x : V, IsEigenvector T α x

/-- The point spectrum (set of eigenvalues) of `T` (Definition 8.1.2). -/
def pointSpectrum (T : V →ₗ[F] V) : Set F :=
  {α : F | IsEigenvalue T α}

/-- The eigenspace `E(T; α) = ker(T - α I)` (Definition 8.1.2). -/
def eigenspace (T : V →ₗ[F] V) (α : F) : Submodule F V :=
  LinearMap.ker (T - α • LinearMap.id)

/-- The characteristic polynomial `p_A(x) = det(A - x I_n)` of a matrix `A`
(Definition 8.1.7). -/
def charPolyMat {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Polynomial F :=
  (A.map (Polynomial.C : F →+* Polynomial F) -
    (Polynomial.X : Polynomial F) • (1 : Matrix (Fin n) (Fin n) (Polynomial F))).det

/-- The characteristic polynomial `p_T(x) = det([T]_D - x I_n)` of an operator `T` on a
finite-dimensional vector space `V` (Definition 8.1.15; basis-independence is Corollary 8.1.14). -/
def charPolyMap [FiniteDimensional F V] (T : V →ₗ[F] V) : Polynomial F :=
  charPolyMat (LinearMap.toMatrix (Module.finBasis F V) (Module.finBasis F V) T)

/-- Geometric multiplicity `γ_T(α) = dim E(T; α)` (Definition 8.2.2). -/
def geomMult [FiniteDimensional F V] (T : V →ₗ[F] V) (α : F) : ℕ :=
  Module.finrank F (eigenspace T α)

/-- Algebraic multiplicity `μ_A(α)` as root multiplicity in `p_A(x)` (Definition 8.2.2). -/
def algMultMat {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (α : F) : ℕ :=
  (charPolyMat A).rootMultiplicity α

/-- Algebraic multiplicity `μ_T(α)` as root multiplicity in `p_T(x)` (Definition 8.2.2). -/
def algMultMap [FiniteDimensional F V] (T : V →ₗ[F] V) (α : F) : ℕ :=
  (charPolyMap T).rootMultiplicity α

/-- A square matrix is diagonal if all off-diagonal entries vanish (Definition 8.2.6). -/
def IsDiagonalMatrix {n : ℕ} (D : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, i ≠ j → D i j = 0

/-- A square matrix is diagonalisable if it is similar to a diagonal matrix
(Definition 8.2.6). -/
def IsDiagonalisableMat {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ D : Matrix (Fin n) (Fin n) F, IsDiagonalMatrix D ∧ MatrixSimilar A D

/-- A linear operator `T` on a finite-dimensional space `V` is diagonalisable if there exists an
ordered basis `D` in which `[T]_D^D` is diagonal (Definition 8.2.6). -/
def IsDiagonalisableMap [FiniteDimensional F V] (T : V →ₗ[F] V) : Prop :=
  ∃ D : Module.Basis (Fin (Module.finrank F V)) F V,
    IsDiagonalMatrix (LinearMap.toMatrix D D T)

/-- Theorem 8.1.5 : equivalent characterizations of `α` being an eigenvalue of a matrix `A`. -/
theorem eigenvalue_matrix_tfae {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (α : F) :
    List.TFAE
      [ IsEigenvalue (Matrix.mulVecLin A) α,
        (A - α • (1 : Matrix (Fin n) (Fin n) F)).det = 0,
        ¬ IsUnit (A - α • (1 : Matrix (Fin n) (Fin n) F)),
        matrixRank (A - α • (1 : Matrix (Fin n) (Fin n) F)) < n ] := by
  sorry

/-- Proposition 8.1.9 : the determinant of an `n × n` matrix of polynomials of degree at most `1`
has degree at most `n`. -/
theorem det_poly_natDegree_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial F))
    (hdeg : ∀ i j : Fin n, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ n := by
  sorry

/-- Theorem 8.1.10 : the characteristic polynomial of an `n × n` matrix has degree `n`. -/
theorem charPolyMat_natDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (charPolyMat A).natDegree = n := by
  sorry

/-- Corollary 8.1.11 : an `n × n` matrix has at most `n` distinct eigenvalues. -/
theorem card_eigenvalues_le {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (pointSpectrum (Matrix.mulVecLin A)).Finite ∧
    ∀ S : Finset F, (∀ α ∈ S, IsEigenvalue (Matrix.mulVecLin A) α) → S.card ≤ n := by
  sorry

/-- Proposition 8.1.13 : similar matrices have the same characteristic polynomial. -/
theorem charPolyMat_eq_of_similar {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (h : MatrixSimilar A B) :
    charPolyMat A = charPolyMat B := by
  sorry

/-- Corollary 8.1.14 : `charPolyMat ([T]_D^D)` is independent of the choice of ordered basis `D`. -/
theorem charPolyMat_toMatrix_independent_of_basis {n : ℕ}
    (D C : Module.Basis (Fin n) F V) (T : V →ₗ[F] V) :
    charPolyMat (LinearMap.toMatrix D D T) = charPolyMat (LinearMap.toMatrix C C T) := by
  sorry

/-- Proposition 8.2.4 : for any eigenvalue `α` of `T`, the geometric multiplicity is at most the
algebraic multiplicity: `γ_T(α) ≤ μ_T(α)`. -/
theorem geomMult_le_algMult [FiniteDimensional F V] (T : V →ₗ[F] V) {α : F}
    (hα : IsEigenvalue T α) :
    geomMult T α ≤ algMultMap T α := by
  sorry

/-- Theorem 8.2.5 : eigenvectors corresponding to distinct eigenvalues are linearly independent. -/
theorem eigenvectors_distinct_eigenvalues_linIndep (T : V →ₗ[F] V) {α β : F} {x y : V}
    (hαβ : α ≠ β) (hx : IsEigenvector T α x) (hy : IsEigenvector T β y) :
    LinearIndependent F ![x, y] := by
  sorry

/-- Proposition 8.2.9 : `T` is diagonalisable if and only if `V` has an ordered basis consisting
of eigenvectors of `T`. -/
theorem isDiagonalisableMap_iff_basis_of_eigenvectors [FiniteDimensional F V] (T : V →ₗ[F] V) :
    IsDiagonalisableMap T ↔
      ∃ D : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ i, ∃ α : F, IsEigenvector T α (D i) := by
  sorry

/-- Theorem 8.2.10 : `T` is diagonalisable if and only if its characteristic polynomial splits
into linear factors over `F` and `γ_T(α) = μ_T(α)` for every eigenvalue `α`. -/
theorem isDiagonalisableMap_iff_splits_and_mult_eq [FiniteDimensional F V] (T : V →ₗ[F] V) :
    IsDiagonalisableMap T ↔
      (charPolyMap T).Splits ∧
      ∀ α : F, IsEigenvalue T α → geomMult T α = algMultMap T α := by
  sorry

/-- Theorem 8.2.12 : if `T` on an `n`-dimensional space `V` has `n` distinct eigenvalues in `F`,
then `T` is diagonalisable. -/
theorem isDiagonalisableMap_of_distinct_eigenvalues [FiniteDimensional F V] (T : V →ₗ[F] V)
    (h : ∃ S : Finset F, S.card = Module.finrank F V ∧ ∀ α ∈ S, IsEigenvalue T α) :
    IsDiagonalisableMap T := by
  sorry

end Chapter8

end MATH146
