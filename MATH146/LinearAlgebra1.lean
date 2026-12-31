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
* Proofs are currently left as `sorry`.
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
  sorry

/-- **Axiom of Choice, choice function form**: the Axiom of Choice is equivalent to the existence of
a choice function on the collection of nonempty subsets of any nonempty set. -/
theorem ac_iff_choice_function.{u} :
    AxiomOfChoice.{u} ↔
      ∀ (X : Type u), Nonempty X →
        ∃ g : {Y : Set X // Y.Nonempty} → X, ∀ Y, g Y ∈ Y.1 := by
  sorry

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
theorem vector_cancellation {x y z : V} (h : x + y = x + z) : y = z := by
  sorry

/-- **Uniqueness of the zero vector**: the zero vector of a vector space is unique. -/
theorem zero_unique {z : V} (hz : ∀ x : V, x + z = x) : z = 0 := by
  sorry

/-- **Uniqueness of additive inverses**: the additive inverse of a vector is unique. -/
theorem neg_unique {x y : V} (h : x + y = 0) : y = -x := by
  sorry

/-- **Scalar multiplication by zero**: `0 • x = 0` for all `x ∈ V`. -/
theorem zero_smul_vs (x : V) : (0 : F) • x = 0 := by
  sorry

/-- **Negation of the scalar**: `(-κ) • x = -(κ • x)` for all `κ ∈ F` and `x ∈ V`. -/
theorem neg_smul_vs (κ : F) (x : V) : (-κ) • x = -(κ • x) := by
  sorry

/-- **Scalar multiple of the zero vector**: `κ • 0 = 0` for all `κ ∈ F`. -/
theorem smul_zero_vs (κ : F) : κ • (0 : V) = 0 := by
  sorry

/-- **Negation of a scalar multiple**: `-(κ • x) = κ • (-x)` for all `κ ∈ F` and `x ∈ V`. -/
theorem smul_neg_vs (κ : F) (x : V) : -(κ • x) = κ • (-x) := by
  sorry

/-- **Subspace Test**: equivalent characterizations of a subspace `W ⊆ V`. -/
theorem subspace_test (W : Set V) :
    List.TFAE
      [ IsSubspace F W,
        W.Nonempty ∧
          ∀ (κ : F), ∀ w₁ ∈ W, ∀ w₂ ∈ W, κ • w₁ ∈ W ∧ w₁ + w₂ ∈ W,
        W.Nonempty ∧
          ∀ (κ : F), ∀ w₁ ∈ W, ∀ w₂ ∈ W, κ • w₁ + w₂ ∈ W ] := by
  sorry

/-- **Intersection of subspaces**: an arbitrary intersection of subspaces of `V` is a subspace of
`V`. -/
theorem iInter_subspace {Λ : Type*} (W : Λ → Submodule F V) :
    IsSubspace F (⋂ l, (W l : Set V)) := by
  sorry

/-- **Criterion for a coset to be a subspace**: a coset `v + W` is a subspace of `V` if and only if
`v ∈ W`. -/
theorem coset_isSubspace_iff (v : V) (W : Submodule F V) :
    IsSubspace F (coset v W) ↔ v ∈ W := by
  sorry

/-- **Equality of cosets**: `x + W = y + W` if and only if `x - y ∈ W`. -/
theorem coset_eq_iff (x y : V) (W : Submodule F V) :
    coset x W = coset y W ↔ x - y ∈ W := by
  sorry

/-- **Coset operations are well-defined**: coset addition and scalar multiplication are
well-defined. -/
theorem coset_add_smul_wellDefined {W : Submodule F V} {x₁ x₂ y₁ y₂ : V} (κ : F)
    (hx : coset x₁ W = coset x₂ W) (hy : coset y₁ W = coset y₂ W) :
    coset (x₁ + y₁) W = coset (x₂ + y₂) W ∧
    coset (κ • x₁) W = coset (κ • x₂) W := by
  sorry

/-- **Quotient space**: the quotient `V ⧸ W` is a vector space over `F` whose operations agree with
coset addition and scalar multiplication via the quotient map. -/
theorem quotient_mkQ_coset_compat (W : Submodule F V) (κ : F) (x y : V) :
    Submodule.mkQ W (x + y) = Submodule.mkQ W x + Submodule.mkQ W y ∧
    Submodule.mkQ W (κ • x) = κ • Submodule.mkQ W x ∧
    (Submodule.mkQ W x = Submodule.mkQ W y ↔ coset x W = coset y W) := by
  sorry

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
    ∀ W : Submodule F V, S ⊆ (W : Set V) → Submodule.span F S ≤ W := by
  sorry

/-- **Linear dependence of an extended set**: if `S` is linearly independent and `x ∉ S`, then
`insert x S` is linearly dependent if and only if `x ∈ span S`. -/
theorem not_linIndep_insert_iff_mem_span {S : Set V} {x : V}
    (hS : IsLinIndep F S) (hx : x ∉ S) :
    ¬ IsLinIndep F (insert x S) ↔ x ∈ Submodule.span F S := by
  sorry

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
  sorry

/-- **Unique representation in a basis**: `B` is a basis of `V` if and only if every vector in `V`
can be written uniquely as a finite linear combination of elements of `B`. -/
theorem isHamelBasis_iff_unique_linearCombination (B : Set V) :
    IsHamelBasis F B ↔
      ∀ x : V, ∃! c : B →₀ F, Finsupp.linearCombination F ((↑) : B → V) c = x := by
  sorry

/-- **Spanning sets contain a basis**: every finite spanning set of `V` contains a basis of `V`. -/
theorem exists_subset_basis_of_finset_span {S : Finset V}
    (hS : Submodule.span F (S : Set V) = ⊤) :
    ∃ B : Finset V, B ⊆ S ∧ IsHamelBasis F (B : Set V) := by
  sorry

/-- **Equality of spans**: if `T ⊆ span S` and `S ⊆ span T`, then `span S = span T`. -/
theorem span_eq_of_subset_span {S T : Set V}
    (hTS : T ⊆ (Submodule.span F S : Set V)) (hST : S ⊆ (Submodule.span F T : Set V)) :
    Submodule.span F S = Submodule.span F T := by
  sorry

/-- **Exchange Lemma**: exchange property for spans. -/
theorem exchange_span {S₀ : Set V} {s y : V}
    (hy : y ∈ Submodule.span F (insert s S₀)) (hy0 : y ∉ Submodule.span F S₀) :
    s ∈ Submodule.span F (insert y S₀) ∧
    Submodule.span F (insert s S₀) = Submodule.span F (insert y S₀) := by
  sorry

/-- **Exchange Lemma with an additional set**: exchange property with an additional subset `C`. -/
theorem exchange_span_union {S₀ C : Set V} {s y : V}
    (hy : y ∈ Submodule.span F (insert s S₀)) (hy0 : y ∉ Submodule.span F S₀) :
    Submodule.span F (insert s S₀ ∪ C) = Submodule.span F (insert y S₀ ∪ C) := by
  sorry

/-- **Steinitz's Replacement Theorem**: a linearly independent set `L` inside the span of a finite
set `S` has `|L| ≤ |S|` and can replace `|L|` elements of `S` while preserving the span. -/
theorem steinitz_replacement {S L : Finset V}
    (hL : IsLinIndep F (L : Set V))
    (hLS : (L : Set V) ⊆ (Submodule.span F (S : Set V) : Set V)) :
    L.card ≤ S.card ∧
    ∃ H : Finset V, H ⊆ S ∧ H.card = S.card - L.card ∧
      Submodule.span F (S : Set V) = Submodule.span F ((L : Set V) ∪ (H : Set V)) := by
  sorry

/-- **Invariance of dimension**: if `V` has a finite basis of cardinality `d`, then every basis of
`V` is finite and has the same cardinality `d`. -/
theorem basis_card_eq {B : Finset V} {D : Set V}
    (hB : IsHamelBasis F (B : Set V)) (hD : IsHamelBasis F D) :
    ∃ D' : Finset V, (D' : Set V) = D ∧ D'.card = B.card := by
  sorry

/-- **Size of spanning sets**: in a finite-dimensional space `V`, every finite spanning set has size
at least `dim V`, and one of size `dim V` is a basis. -/
theorem finset_span_card_ge_finrank [FiniteDimensional F V] {S : Finset V}
    (hS : Submodule.span F (S : Set V) = ⊤) :
    Module.finrank F V ≤ S.card ∧
    (S.card = Module.finrank F V → IsHamelBasis F (S : Set V)) := by
  sorry

/-- **Size of linearly independent sets**: in a finite-dimensional space `V`, every linearly
independent set is finite with at most `dim V` elements, and one with `dim V` elements is a
basis. -/
theorem linIndep_finite_and_ncard_le_finrank [FiniteDimensional F V] {L : Set V}
    (hL : IsLinIndep F L) :
    L.Finite ∧ L.ncard ≤ Module.finrank F V ∧
    (L.ncard = Module.finrank F V → IsHamelBasis F L) := by
  sorry

/-- **Extension to a basis**: in a finite-dimensional space `V`, every linearly independent subset
can be extended to a basis of `V`. -/
theorem linIndep_extend_to_basis [FiniteDimensional F V] {L : Set V}
    (hL : IsLinIndep F L) :
    ∃ B : Set V, L ⊆ B ∧ IsHamelBasis F B := by
  sorry

/-- **Dimension of a subspace**: every subspace `W` of a finite-dimensional space `V` is
finite-dimensional with `dim W ≤ dim V`, and equality forces `W = V`. -/
theorem subspace_finrank_le [FiniteDimensional F V] (W : Submodule F V) :
    FiniteDimensional F W ∧
    Module.finrank F W ≤ Module.finrank F V ∧
    (Module.finrank F W = Module.finrank F V → W = ⊤) := by
  sorry

/-- **Sum of finite-dimensional subspaces**: the sum of two finite-dimensional subspaces is
finite-dimensional. -/
theorem sup_finiteDimensional {Y Z : Submodule F V}
    [FiniteDimensional F Y] [FiniteDimensional F Z] :
    FiniteDimensional F ↥(Y ⊔ Z) := by
  sorry

/-- **Dimension formula for sums of subspaces**: `dim (Y + Z) + dim (Y ∩ Z) = dim Y + dim Z`. -/
theorem dimension_formula_sup_inf {Y Z : Submodule F V}
    [FiniteDimensional F Y] [FiniteDimensional F Z] :
    Module.finrank F ↥(Y ⊔ Z) + Module.finrank F ↥(Y ⊓ Z) =
      Module.finrank F Y + Module.finrank F Z := by
  sorry

/-- **Dimension criterion for direct sums**: if `Y + Z = V`, then `Y ∩ Z = {0}` if and only if `dim
V = dim Y + dim Z`. -/
theorem inf_eq_bot_iff_finrank_eq_add [FiniteDimensional F V] {Y Z : Submodule F V}
    (hYZ : Y ⊔ Z = ⊤) :
    Y ⊓ Z = ⊥ ↔ Module.finrank F V = Module.finrank F Y + Module.finrank F Z := by
  sorry

/-- **Existence of complements**: every subspace of a finite-dimensional space admits a complement.
-/
theorem exists_complement_subspace [FiniteDimensional F V] (Y : Submodule F V) :
    ∃ Z : Submodule F V, Y ⊔ Z = ⊤ ∧ Y ⊓ Z = ⊥ := by
  sorry

/-- **Basis of a quotient space**: extending a basis of `W` to a basis of `V` projects the remaining
basis vectors to a basis of `V ⧸ W`. -/
theorem quotient_basis_of_basis_extension {k r : ℕ} (W : Submodule F V)
    (b : Module.Basis (Fin (k + r)) F V)
    (hW : Submodule.span F (Set.range (fun i : Fin k ↦ b (Fin.castAdd r i))) = W) :
    LinearIndependent F (fun j : Fin r ↦ Submodule.mkQ W (b (Fin.natAdd k j))) ∧
    Submodule.span F
      (Set.range (fun j : Fin r ↦ Submodule.mkQ W (b (Fin.natAdd k j)))) = ⊤ := by
  sorry

/-- **Dimension of a quotient space**: `dim V = dim W + dim (V ⧸ W)` for any subspace `W` of a
finite-dimensional vector space `V`. -/
theorem finrank_eq_finrank_add_finrank_quotient [FiniteDimensional F V] (W : Submodule F V) :
    Module.finrank F V = Module.finrank F W + Module.finrank F (V ⧸ W) := by
  sorry

/-- **Existence of a Hamel basis**: every vector space over a field admits a Hamel basis. -/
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

/-- A linear map `T : V →ₗ[F] W` is invertible if it has a two-sided linear inverse. -/
def IsInvertibleLinearMap (T : V →ₗ[F] W) : Prop :=
  ∃ R : W →ₗ[F] V, R ∘ₗ T = LinearMap.id ∧ T ∘ₗ R = LinearMap.id

/-- Two square matrices `A, B` are similar if `B = Q⁻¹ * A * Q` for some invertible `Q`. -/
def MatrixSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ B = Q⁻¹ * A * Q

/-- Two linear operators `S, T : V →ₗ[F] V` are similar if `T = Q⁻¹ ∘ S ∘ Q` for some automorphism
`Q : V ≃ₗ[F] V`. -/
def LinearMapSimilar (S T : V →ₗ[F] V) : Prop :=
  ∃ Q : V ≃ₗ[F] V, T = Q.symm.toLinearMap ∘ₗ S ∘ₗ Q.toLinearMap

/-- **Vector space of linear maps**: the linear maps `V → W` form a subspace of the function space
`V → W`. -/
theorem linearMap_subspace_of_functions :
    IsSubspace F {f : V → W | ∀ (κ : F) (x y : V), f (κ • x + y) = κ • f x + f y} := by
  sorry

/-- **Range is spanned by the image of a spanning set**: if `S` spans `V`, then `T(S)` spans `range
T`. -/
theorem range_eq_span_image (T : V →ₗ[F] W) {S : Set V} (hS : Submodule.span F S = ⊤) :
    LinearMap.range T = Submodule.span F (T '' S) := by
  sorry

/-- **Dimension Theorem / Rank–Nullity Theorem**: `nullity(T) + rank(T) = dim(V)`. -/
theorem rank_nullity [FiniteDimensional F V] (T : V →ₗ[F] W) :
    Module.finrank F (LinearMap.ker T) + Module.finrank F (LinearMap.range T) =
      Module.finrank F V := by
  sorry

/-- **Kernel criterion for injectivity**: a linear map is injective if and only if its kernel is
`{0}`. -/
theorem injective_iff_ker_eq_bot (T : V →ₗ[F] W) :
    Function.Injective T ↔ LinearMap.ker T = ⊥ := by
  sorry

/-- **Injective ⇔ surjective ⇔ full rank in equal dimensions**: for a linear map between
finite-dimensional spaces of equal dimension, injectivity, surjectivity, and full rank are
equivalent. -/
theorem tfae_injective_surjective_rank_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (hdim : Module.finrank F V = Module.finrank F W) (T : V →ₗ[F] W) :
    List.TFAE
      [ Function.Injective T,
        Function.Surjective T,
        Module.finrank F (LinearMap.range T) = Module.finrank F V ] := by
  sorry

/-- **Linear extension from a basis**: a linear map is uniquely determined by its values on a basis.
-/
theorem existsUnique_linearMap_on_basis {ι : Type*} (b : Module.Basis ι F V) (w : ι → W) :
    ∃! T : V →ₗ[F] W, ∀ i, T (b i) = w i := by
  sorry

/-- **Matrix of a sum**: `[R + T]_D^C = [R]_D^C + [T]_D^C`. -/
theorem toMatrix_add {m n : ℕ} (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W)
    (R T : V →ₗ[F] W) :
    LinearMap.toMatrix D C (R + T) = LinearMap.toMatrix D C R + LinearMap.toMatrix D C T := by
  sorry

/-- **Matrix of a scalar multiple**: `[κ • T]_D^C = κ • [T]_D^C`. -/
theorem toMatrix_smul {m n : ℕ} (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W)
    (κ : F) (T : V →ₗ[F] W) :
    LinearMap.toMatrix D C (κ • T) = κ • LinearMap.toMatrix D C T := by
  sorry

/-- **Linear maps correspond to matrices**: `T ↦ [T]_D^C` is a bijection `(V →ₗ[F] W) → Matrix (Fin
m) (Fin n) F`. -/
theorem toMatrix_bijective {m n : ℕ} (D : Module.Basis (Fin n) F V)
    (C : Module.Basis (Fin m) F W) :
    Function.Bijective
      (LinearMap.toMatrix D C : (V →ₗ[F] W) → Matrix (Fin m) (Fin n) F) := by
  sorry

/-- **Algebraic laws of composition**: algebraic laws for composition of linear maps. -/
theorem linearMap_comp_laws (κ : F)
    (R R₁ R₂ : V →ₗ[F] W) (S S₁ S₂ : W →ₗ[F] Y) (T : Y →ₗ[F] Z) :
    S ∘ₗ (R₁ + R₂) = S ∘ₗ R₁ + S ∘ₗ R₂ ∧
    (S₁ + S₂) ∘ₗ R = S₁ ∘ₗ R + S₂ ∘ₗ R ∧
    T ∘ₗ (S ∘ₗ R) = (T ∘ₗ S) ∘ₗ R ∧
    (LinearMap.id ∘ₗ R = R ∧ R ∘ₗ LinearMap.id = R) ∧
    (κ • (S ∘ₗ R) = (κ • S) ∘ₗ R ∧ κ • (S ∘ₗ R) = S ∘ₗ (κ • R)) := by
  sorry

/-- **Matrix of a composition**: matrix representation of a composition of linear maps. -/
theorem toMatrix_comp {m n p : ℕ}
    (D : Module.Basis (Fin n) F V) (M : Module.Basis (Fin m) F W) (C : Module.Basis (Fin p) F Y)
    (R : V →ₗ[F] W) (S : W →ₗ[F] Y) :
    LinearMap.toMatrix D C (S ∘ₗ R) =
      LinearMap.toMatrix M C S * LinearMap.toMatrix D M R := by
  sorry

/-- **Matrix of a composition of operators**: `[S ∘ R]_D^D = [S]_D^D * [R]_D^D` for operators on
`V`. -/
theorem toMatrix_comp_self {n : ℕ} (D : Module.Basis (Fin n) F V) (R S : V →ₗ[F] V) :
    LinearMap.toMatrix D D (S ∘ₗ R) =
      LinearMap.toMatrix D D S * LinearMap.toMatrix D D R := by
  sorry

/-- **Algebraic laws of matrix multiplication**: distributivity, scalar compatibility, identity laws
for matrix multiplication, and `[id]_D^D = 1`. -/
theorem matrix_algebra_laws {m n p : ℕ} (κ : F) (D : Module.Basis (Fin n) F V)
    (A A₁ A₂ : Matrix (Fin n) (Fin p) F) (B B₁ B₂ : Matrix (Fin m) (Fin n) F) :
    (B * (A₁ + A₂) = B * A₁ + B * A₂ ∧ (B₁ + B₂) * A = B₁ * A + B₂ * A) ∧
    (κ • (B * A) = (κ • B) * A ∧ κ • (B * A) = B * (κ • A)) ∧
    ((1 : Matrix (Fin n) (Fin n) F) * A = A ∧ A * (1 : Matrix (Fin p) (Fin p) F) = A) ∧
    LinearMap.toMatrix D D LinearMap.id = 1 := by
  sorry

/-- **Coordinates of `T x`**: `[T x]_C = [T]_D^C *ᵥ [x]_D`. -/
theorem repr_apply_eq_mulVec {m n : ℕ}
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W)
    (T : V →ₗ[F] W) (x : V) :
    C.repr (T x) = (LinearMap.toMatrix D C T).mulVec (D.repr x) := by
  sorry

/-- **Inverse of a linear bijection is linear**: the set-theoretic inverse of a bijective linear map
is linear. -/
theorem inverse_of_bijective_is_linear (T : V →ₗ[F] W) (R : W → V)
    (hRT : R ∘ T = id) (hTR : T ∘ R = id) :
    ∀ (κ : F) (w₁ w₂ : W), R (κ • w₁ + w₂) = κ • R w₁ + R w₂ := by
  sorry

/-- **Isomorphic spaces have equal dimension**: isomorphic vector spaces have the same
finite-dimensionality and dimension. -/
theorem equiv_finiteDimensional_and_finrank (e : V ≃ₗ[F] W) :
    (FiniteDimensional F V ↔ FiniteDimensional F W) ∧
    (FiniteDimensional F V → Module.finrank F V = Module.finrank F W) := by
  sorry

/-- **Injective ⇔ invertible ⇔ surjective in equal dimensions**: for a linear map between
finite-dimensional spaces of equal dimension, injectivity, invertibility, and surjectivity are
equivalent. -/
theorem tfae_inj_inv_surj_of_finrank_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (hdim : Module.finrank F V = Module.finrank F W) (T : V →ₗ[F] W) :
    List.TFAE [Function.Injective T, IsInvertibleLinearMap T, Function.Surjective T] := by
  sorry

/-- **Injective ⇔ left-invertible**: a linear map is injective if and only if it is left-invertible.
-/
theorem injective_iff_left_invertible (T : V →ₗ[F] W) :
    Function.Injective T ↔ ∃ R : W →ₗ[F] V, R ∘ₗ T = LinearMap.id := by
  sorry

/-- **Surjective ⇔ right-invertible**: a linear map is surjective if and only if it is
right-invertible. -/
theorem surjective_iff_right_invertible (T : V →ₗ[F] W) :
    Function.Surjective T ↔ ∃ R : W →ₗ[F] V, T ∘ₗ R = LinearMap.id := by
  sorry

/-- **One-sided invertibility in equal dimensions**: for a linear map between finite-dimensional
spaces of equal dimension, left-invertibility, invertibility, and right-invertibility are
equivalent. -/
theorem tfae_left_inv_right_of_finrank_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (hdim : Module.finrank F V = Module.finrank F W) (T : V →ₗ[F] W) :
    List.TFAE
      [ ∃ R : W →ₗ[F] V, R ∘ₗ T = LinearMap.id,
        IsInvertibleLinearMap T,
        ∃ R : W →ₗ[F] V, T ∘ₗ R = LinearMap.id ] := by
  sorry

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
  sorry

/-- **Matrix criterion for invertibility**: a linear map between `n`-dimensional spaces is
invertible if and only if its matrix is invertible, and `[T⁻¹]_C^D = ([T]_D^C)⁻¹`. -/
theorem isInvertible_iff_toMatrix_isUnit {n : ℕ}
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin n) F W) (T : V →ₗ[F] W) :
    (IsInvertibleLinearMap T ↔ IsUnit (LinearMap.toMatrix D C T)) ∧
    (∀ e : V ≃ₗ[F] W,
      LinearMap.toMatrix C D e.symm.toLinearMap = (LinearMap.toMatrix D C e.toLinearMap)⁻¹) := by
  sorry

/-- **Classification of vector spaces by basis cardinality**: two vector spaces over `F` are
isomorphic if and only if they have bases of the same cardinality. -/
theorem nonempty_linearEquiv_iff_basis_equiv :
    Nonempty (V ≃ₗ[F] W) ↔
      ∃ (B₁ : Set V) (B₂ : Set W),
        IsHamelBasis F B₁ ∧ IsHamelBasis F B₂ ∧ Nonempty (B₁ ≃ B₂) := by
  sorry

/-- **Finite-dimensional spaces are coordinate spaces**: every finite-dimensional vector space `V`
is isomorphic to `Fin (dim V) → F`. -/
theorem nonempty_linearEquiv_fin_fun [FiniteDimensional F V] :
    Nonempty (V ≃ₗ[F] (Fin (Module.finrank F V) → F)) := by
  sorry

/-- **Standard representation**: the standard coordinate representation `ϱ_D` associated to an
ordered basis `D` is a linear isomorphism. -/
theorem standard_representation_bijective {n : ℕ} (D : Module.Basis (Fin n) F V) :
    Function.Bijective (D.equivFun : V → (Fin n → F)) := by
  sorry

/-- **Dimension of the space of linear maps**: `dim L(V, W) = dim W * dim V`. -/
theorem finrank_linearMap_eq_mul [FiniteDimensional F V] [FiniteDimensional F W] :
    Module.finrank F (V →ₗ[F] W) = Module.finrank F W * Module.finrank F V := by
  sorry

/-- **First Isomorphism Theorem**: if `T : V →ₗ[F] W` is surjective, then `V ⧸ ker T ≃ₗ[F] W` via
the induced map. -/
theorem first_isomorphism_theorem (T : V →ₗ[F] W) (hT : Function.Surjective T) :
    ∃ e : (V ⧸ LinearMap.ker T) ≃ₗ[F] W,
      e.toLinearMap ∘ₗ Submodule.mkQ (LinearMap.ker T) = T := by
  sorry

/-- **Change of coordinate matrix**: the change of coordinate matrix `Q = [I_V]_D^C` is invertible
with `Q⁻¹ = [I_V]_C^D`, and `[v]_C = Q *ᵥ [v]_D`. -/
theorem change_of_coord_matrix {n : ℕ} (D C : Module.Basis (Fin n) F V) :
    let Q := LinearMap.toMatrix D C (LinearMap.id : V →ₗ[F] V)
    IsUnit Q ∧
    Q⁻¹ = LinearMap.toMatrix C D (LinearMap.id : V →ₗ[F] V) ∧
    ∀ v : V, C.repr v = Q.mulVec (D.repr v) := by
  sorry

/-- **Change of basis formula**: change of basis formula `[T]_D^D = Q⁻¹ * [T]_C^C * Q` where `Q =
[I_V]_D^C`. -/
theorem change_of_basis_matrix_operator {n : ℕ} (D C : Module.Basis (Fin n) F V)
    (T : V →ₗ[F] V) :
    let Q := LinearMap.toMatrix D C (LinearMap.id : V →ₗ[F] V)
    LinearMap.toMatrix D D T = Q⁻¹ * LinearMap.toMatrix C C T * Q := by
  sorry

/-- **Dual basis**: the dual basis `D#` of an ordered basis `D` is a basis of `V#` satisfying
`γ_j(d_i) = δ_{ij}`. -/
theorem dual_basis_isHamelBasis {n : ℕ} (D : Module.Basis (Fin n) F V) :
    IsHamelBasis F (Set.range D.dualBasis) ∧
    ∀ i j : Fin n, D.dualBasis j (D i) = if i = j then 1 else 0 := by
  sorry

/-- **Matrix of the adjoint map**: the matrix of the dual map `T#` relative to the dual bases is the
transpose of the matrix of `T`. -/
theorem toMatrix_dualMap {m n : ℕ}
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W) (T : V →ₗ[F] W) :
    LinearMap.toMatrix C.dualBasis D.dualBasis T.dualMap = (LinearMap.toMatrix D C T)ᵀ := by
  sorry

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
  sorry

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
  sorry

/-- **Rank of a map equals rank of its matrix**: the rank of a linear map equals the rank of its
matrix relative to any ordered bases. -/
theorem finrank_range_eq_matrixRank {m n : ℕ} {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (D : Module.Basis (Fin n) F V) (C : Module.Basis (Fin m) F W) (T : V →ₗ[F] W) :
    Module.finrank F (LinearMap.range T) = matrixRank (LinearMap.toMatrix D C T) := by
  sorry

/-- **Rank of a product**: `rank(A * B) ≤ min(rank(A), rank(B))`. -/
theorem matrixRank_mul_le {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin p) F) :
    matrixRank (A * B) ≤ min (matrixRank A) (matrixRank B) := by
  sorry

/-- **Rank is invariant under invertible factors**: multiplying on the left or right by invertible
matrices preserves rank. -/
theorem matrixRank_mul_isUnit {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F)
    (R : Matrix (Fin m) (Fin m) F) (S : Matrix (Fin n) (Fin n) F)
    (hR : IsUnit R) (hS : IsUnit S) :
    matrixRank A = matrixRank (R * A) ∧
    matrixRank A = matrixRank (A * S) ∧
    matrixRank A = matrixRank (R * A * S) := by
  sorry

/-- **Rank is invariant under elementary operations**: elementary row and column operations preserve
matrix rank. -/
theorem elemOp_preserves_matrixRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (E : Matrix (Fin m) (Fin m) F) (E' : Matrix (Fin n) (Fin n) F)
    (hE : IsElemMatrix E) (hE' : IsElemMatrix E') :
    matrixRank (E * A) = matrixRank A ∧ matrixRank (A * E') = matrixRank A := by
  sorry

/-- **Rank equals column rank**: `rank(A) = dim(Col(A))`. -/
theorem matrixRank_eq_finrank_colSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matrixRank A = Module.finrank F (colSpace A) := by
  sorry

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
  sorry

/-- **Rank normal form**: a matrix `A` of rank `r` satisfies `r ≤ min m n` and can be transformed by
elementary row and column operations into `diag(I_r, 0)`. -/
theorem matrixRank_normal_form {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    let r := matrixRank A
    r ≤ min m n ∧
    ∃ (B : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin n) (Fin n) F),
      IsElemProduct B ∧ IsElemProduct C ∧ B * A * C = diagBlock m n r := by
  sorry

/-- **Rank normal form, invertible matrix version**: for any `A` of rank `r`, there exist invertible
matrices `B, C` such that `B * A * C = diag(I_r, 0)`. -/
theorem exists_isUnit_mul_eq_diagBlock {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    let r := matrixRank A
    ∃ (B : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin n) (Fin n) F),
      IsUnit B ∧ IsUnit C ∧ B * A * C = diagBlock m n r := by
  sorry

/-- **Rank of the transpose and row rank**: `rank(Aᵀ) = rank(A)` and `rank(A) = dim(Row(A))`. -/
theorem matrixRank_transpose_and_rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matrixRank Aᵀ = matrixRank A ∧ matrixRank A = Module.finrank F (rowSpace A) := by
  sorry

/-- **Invertible ⇔ product of elementary matrices**: a square matrix is invertible if and only if it
is a finite product of elementary matrices. -/
theorem isUnit_iff_isElemProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    IsUnit A ↔ IsElemProduct A := by
  sorry

/-- **Solution space of a homogeneous system**: the solution set of a homogeneous system `A x = 0`
is `ker(L_A)`, a subspace of dimension `n - rank(A)`. -/
theorem homogeneous_solSet_subspace_and_finrank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    solSet A 0 = (LinearMap.ker (Matrix.mulVecLin A) : Set (Fin n → F)) ∧
    IsSubspace F (solSet A 0) ∧
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin A)) = n - matrixRank A := by
  sorry

/-- **Nontrivial solutions of underdetermined homogeneous systems**: a homogeneous system with fewer
equations than unknowns (`m < n`) has a nonzero solution. -/
theorem homogeneous_nontrivial_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (hmn : m < n) :
    ∃ x : Fin n → F, x ≠ 0 ∧ A.mulVec x = 0 := by
  sorry

/-- **Structure of the solution set**: if `s₀` is a particular solution of `A x = b`, then `Sol(A,
b) = s₀ + Sol(A, 0)`. -/
theorem solSet_eq_translate_homogeneous {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) {s₀ : Fin n → F} (hs₀ : s₀ ∈ solSet A b) :
    solSet A b = {x : Fin n → F | ∃ k ∈ solSet A 0, x = s₀ + k} := by
  sorry

/-- **Unique solvability of square systems**: for square `A`, invertibility yields the unique
solution `A⁻¹ b`, and conversely uniqueness of a solution implies `A` is invertible. -/
theorem square_solSet_unique_iff_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) :
    (IsUnit A → solSet A b = {A⁻¹.mulVec b}) ∧
    ((∃! x : Fin n → F, A.mulVec x = b) → IsUnit A) := by
  sorry

/-- **Rank criterion for consistency**: `A x = b` is consistent if and only if `rank(A) = rank([A |
b])`. -/
theorem consistent_iff_matrixRank_augment {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) :
    (solSet A b).Nonempty ↔ matrixRank A = matrixRank (augmentVec A b) := by
  sorry

/-- **Equivalent systems, invertible multiplier**: left-multiplying a linear system by an invertible
matrix preserves its solution set. -/
theorem solSet_eq_of_isUnit_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (C : Matrix (Fin m) (Fin m) F) (hC : IsUnit C) :
    solSet A b = solSet (C * A) (C.mulVec b) := by
  sorry

/-- **Equivalent systems, elementary row operations**: applying finitely many elementary row
operations to `[A | b]` produces an equivalent linear system. -/
theorem solSet_eq_of_elemProduct_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (C : Matrix (Fin m) (Fin m) F) (hC : IsElemProduct C) :
    solSet A b = solSet (C * A) (C.mulVec b) := by
  sorry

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
  sorry

/-- **Row operations preserve column relations**: elementary row operations preserve all linear
dependence relations among the columns of a matrix. -/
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

/-- Cyclically permute the first `q` rows of `A` (`1 ≤ q ≤ n`): rows become `(r_2, ..., r_q, r_1,
r_{q+1}, ..., r_n)`. -/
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
    T.det = ∏ i : Fin n, T i i := by
  sorry

/-- **Row additivity of the determinant**: additivity of the determinant in a single row. -/
theorem det_row_add {n : ℕ} (A B C : Matrix (Fin n) (Fin n) F) (p : Fin n)
    (hrows : ∀ i : Fin n, i ≠ p → A i = B i ∧ A i = C i)
    (hp : A p = B p + C p) :
    A.det = B.det + C.det := by
  sorry

/-- **Determinant under row scaling**: multiplying a row by `κ` multiplies the determinant by `κ`.
-/
theorem det_rowScale {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p : Fin n) (κ : F) :
    (rowScale p κ A).det = κ * A.det := by
  sorry

/-- **Determinant with a zero row**: a matrix with a zero row has determinant `0`. -/
theorem det_eq_zero_of_row_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p : Fin n)
    (hp : A p = 0) :
    A.det = 0 := by
  sorry

/-- **Determinant of `-A`**: `det(-A) = (-1)^n det(A)`. -/
theorem det_neg_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (-A).det = (-1 : F) ^ n * A.det := by
  sorry

/-- **Determinant under a row interchange**: interchanging two distinct rows negates the
determinant. -/
theorem det_rowSwap {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p q : Fin n) (hpq : p ≠ q) :
    (rowSwap p q A).det = -A.det := by
  sorry

/-- **Determinant with two equal rows**: a matrix with two identical rows has determinant `0`. -/
theorem det_eq_zero_of_row_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p q : Fin n)
    (hpq : p ≠ q) (hrow : A p = A q) :
    A.det = 0 := by
  sorry

/-- **Determinant under row addition**: adding a scalar multiple of one row to a different row
leaves the determinant unchanged. -/
theorem det_rowAddMul {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p q : Fin n) (κ : F)
    (hpq : p ≠ q) :
    (rowAddMul p q κ A).det = A.det := by
  sorry

/-- **Determinants of elementary matrices**: determinants of elementary matrices and their left
products. The scalar `κ` may be `0`. -/
theorem det_elemMatrix_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin n) (κ : F) :
    ((elemScale p κ * A).det = κ * A.det ∧ (elemScale (F := F) p κ).det = κ) ∧
    (p ≠ q →
      (elemSwap p q * A).det = -A.det ∧ (elemSwap (F := F) p q).det = -1) ∧
    (p ≠ q →
      (elemAddMul p q κ * A).det = A.det ∧ (elemAddMul (F := F) p q κ).det = 1) := by
  sorry

/-- **Multiplicativity of the determinant**: `det(A * B) = det(A) * det(B)`. -/
theorem det_mul_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    (A * B).det = A.det * B.det := by
  sorry

/-- **Determinant of the inverse**: if `S` is invertible, then `det(S⁻¹) = (det S)⁻¹`. -/
theorem det_inv_matrix {n : ℕ} (S : Matrix (Fin n) (Fin n) F) (hS : IsUnit S) :
    S⁻¹.det = S.det⁻¹ := by
  sorry

/-- **Similarity invariance of the determinant**: similar matrices have the same determinant. -/
theorem det_eq_of_similar {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) (h : MatrixSimilar A B) :
    A.det = B.det := by
  sorry

/-- **Determinant of a transposed elementary matrix**: for any elementary matrix `E`, `det(Eᵀ) =
det(E)`. -/
theorem det_elemMatrix_transpose {n : ℕ} (E : Matrix (Fin n) (Fin n) F)
    (hE : IsElemMatrix E) :
    Eᵀ.det = E.det := by
  sorry

/-- **Determinant of the transpose**: `det(A) = det(Aᵀ)`. -/
theorem det_transpose_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A.det = Aᵀ.det := by
  sorry

/-- **Column interchange and column linearity**: interchanging two distinct columns negates the
determinant, and the determinant is linear in each column. -/
theorem det_col_swap_and_linear {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin n) (κ : F) (v w : Fin n → F) :
    (p ≠ q → (Matrix.of fun i j ↦ A i (Equiv.swap p q j)).det = -A.det) ∧
    (A.updateCol q (κ • v + w)).det =
      κ * (A.updateCol q v).det + (A.updateCol q w).det := by
  sorry

/-- **Determinant under a cyclic permutation**: cyclically permuting the first `q` rows (or columns)
multiplies the determinant by `(-1)^(q - 1)`. -/
theorem det_cyclic_perm_rows_cols {n : ℕ} (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (A : Matrix (Fin n) (Fin n) F) :
    (cyclicPermRows q hqn A).det = (-1 : F) ^ (q - 1) * A.det ∧
    (cyclicPermCols q hqn A).det = (-1 : F) ^ (q - 1) * A.det := by
  sorry

/-- **Determinant with a standard basis row**: if row `p` of `A` equals `e_q`, then `det(A) =
(-1)^(p + q) det(Â_{pq})`. -/
theorem det_of_row_single {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p q : Fin (n + 1)) (hp : A p = Pi.single q 1) :
    A.det = (-1 : F) ^ (p.1 + q.1) * (A.submatrix p.succAbove q.succAbove).det := by
  sorry

/-- **Cofactor expansion along a row**: cofactor expansion of the determinant along any row `p`. -/
theorem det_cofactor_expansion_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Fin (n + 1)) :
    A.det =
      ∑ j : Fin (n + 1),
        (-1 : F) ^ (p.1 + j.1) * A p j * (A.submatrix p.succAbove j.succAbove).det := by
  sorry

/-- **Cofactor expansion along a column**: cofactor expansion of the determinant along any column
`q`. -/
theorem det_cofactor_expansion_col {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (q : Fin (n + 1)) :
    A.det =
      ∑ i : Fin (n + 1),
        (-1 : F) ^ (i.1 + q.1) * A i q * (A.submatrix i.succAbove q.succAbove).det := by
  sorry

/-- **Finite row additivity of the determinant**: finite additivity of the determinant in a single
row `p`. -/
theorem det_row_finset_sum {m n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (B : Fin m → Matrix (Fin n) (Fin n) F) (p : Fin n)
    (hrows : ∀ k : Fin m, ∀ i : Fin n, i ≠ p → B k i = A i)
    (hp : A p = ∑ k : Fin m, B k p) :
    A.det = ∑ k : Fin m, (B k).det := by
  sorry

/-- **Row expansion in the standard basis**: expansion of `det(A)` along row `p` in terms of
standard basis vectors. -/
theorem det_row_basis_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (p : Fin n) :
    A.det = ∑ j : Fin n, A p j * (A.updateRow p (Pi.single j 1)).det := by
  sorry

/-- **Adjugate formula**: `A * adj(A) = det(A) • I_n`, and if `A` is invertible then `A⁻¹ = det(A)⁻¹
• adj(A)`. -/
theorem mul_adjugate_and_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) F) ∧
    (IsUnit A → A⁻¹ = A.det⁻¹ • A.adjugate) := by
  sorry

/-- **Cramer's Rule**: if `A` is invertible, the unique solution `x` to `A x = b` has coordinates
`x_j = det(A_j(b)) / det(A)`. -/
theorem cramers_rule {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (hA : IsUnit A) :
    solSet A b = {fun j ↦ (A.updateCol j b).det * A.det⁻¹} := by
  sorry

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

/-- **Characterizations of eigenvalues**: equivalent characterizations of `α` being an eigenvalue of
a matrix `A`. -/
theorem eigenvalue_matrix_tfae {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (α : F) :
    List.TFAE
      [ IsEigenvalue (Matrix.mulVecLin A) α,
        (A - α • (1 : Matrix (Fin n) (Fin n) F)).det = 0,
        ¬ IsUnit (A - α • (1 : Matrix (Fin n) (Fin n) F)),
        matrixRank (A - α • (1 : Matrix (Fin n) (Fin n) F)) < n ] := by
  sorry

/-- **Degree bound for polynomial determinants**: the determinant of an `n × n` matrix of
polynomials of degree at most `1` has degree at most `n`. -/
theorem det_poly_natDegree_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial F))
    (hdeg : ∀ i j : Fin n, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ n := by
  sorry

/-- **Degree of the characteristic polynomial**: the characteristic polynomial of an `n × n` matrix
has degree `n`. -/
theorem charPolyMat_natDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (charPolyMat A).natDegree = n := by
  sorry

/-- **Bound on the number of eigenvalues**: an `n × n` matrix has at most `n` distinct eigenvalues.
-/
theorem card_eigenvalues_le {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (pointSpectrum (Matrix.mulVecLin A)).Finite ∧
    ∀ S : Finset F, (∀ α ∈ S, IsEigenvalue (Matrix.mulVecLin A) α) → S.card ≤ n := by
  sorry

/-- **Similarity invariance of the characteristic polynomial**: similar matrices have the same
characteristic polynomial. -/
theorem charPolyMat_eq_of_similar {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (h : MatrixSimilar A B) :
    charPolyMat A = charPolyMat B := by
  sorry

/-- **Basis independence of the characteristic polynomial**: `charPolyMat ([T]_D^D)` is independent
of the choice of ordered basis `D`. -/
theorem charPolyMat_toMatrix_independent_of_basis {n : ℕ}
    (D C : Module.Basis (Fin n) F V) (T : V →ₗ[F] V) :
    charPolyMat (LinearMap.toMatrix D D T) = charPolyMat (LinearMap.toMatrix C C T) := by
  sorry

/-- **Geometric multiplicity ≤ algebraic multiplicity**: for any eigenvalue `α` of `T`, the
geometric multiplicity is at most the algebraic multiplicity: `γ_T(α) ≤ μ_T(α)`. -/
theorem geomMult_le_algMult [FiniteDimensional F V] (T : V →ₗ[F] V) {α : F}
    (hα : IsEigenvalue T α) :
    geomMult T α ≤ algMultMap T α := by
  sorry

/-- **Independence of eigenvectors for distinct eigenvalues**: eigenvectors corresponding to
distinct eigenvalues are linearly independent. -/
theorem eigenvectors_distinct_eigenvalues_linIndep (T : V →ₗ[F] V) {α β : F} {x y : V}
    (hαβ : α ≠ β) (hx : IsEigenvector T α x) (hy : IsEigenvector T β y) :
    LinearIndependent F ![x, y] := by
  sorry

/-- **Diagonalisable ⇔ basis of eigenvectors**: `T` is diagonalisable if and only if `V` has an
ordered basis consisting of eigenvectors of `T`. -/
theorem isDiagonalisableMap_iff_basis_of_eigenvectors [FiniteDimensional F V] (T : V →ₗ[F] V) :
    IsDiagonalisableMap T ↔
      ∃ D : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ i, ∃ α : F, IsEigenvector T α (D i) := by
  sorry

/-- **Diagonalisability criterion**: `T` is diagonalisable if and only if its characteristic
polynomial splits into linear factors over `F` and `γ_T(α) = μ_T(α)` for every eigenvalue `α`. -/
theorem isDiagonalisableMap_iff_splits_and_mult_eq [FiniteDimensional F V] (T : V →ₗ[F] V) :
    IsDiagonalisableMap T ↔
      (charPolyMap T).Splits ∧
      ∀ α : F, IsEigenvalue T α → geomMult T α = algMultMap T α := by
  sorry

/-- **Distinct eigenvalues imply diagonalisable**: if `T` on an `n`-dimensional space `V` has `n`
distinct eigenvalues in `F`, then `T` is diagonalisable. -/
theorem isDiagonalisableMap_of_distinct_eigenvalues [FiniteDimensional F V] (T : V →ₗ[F] V)
    (h : ∃ S : Finset F, S.card = Module.finrank F V ∧ ∀ α ∈ S, IsEigenvalue T α) :
    IsDiagonalisableMap T := by
  sorry

end Chapter8

end MATH146
