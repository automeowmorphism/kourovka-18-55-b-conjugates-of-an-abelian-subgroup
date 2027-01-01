module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PGroup

/-!
# Covering a group of exponent p by the conjugates of an abelian subgroup: the statements

Kourovka Notebook 18.55(b), asked by G. Cutolo: can a locally finite p-group of exponent p be the
union of the conjugates of an abelian proper subgroup? The answer is no, assuming Zel'manov's
theorem that locally finite groups of exponent p satisfy a certain law.
-/

@[expose] public section

namespace Kourovka.«18.55»

open scoped commutatorElement IsMulCommutative

universe u

/-- A group is the union of the conjugates of an abelian proper subgroup. -/
def IsUnionOfConjugatesOfAbelian (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, A ≠ ⊤ ∧ IsMulCommutative A ∧
    (⋃ g : G, (A.map (MulAut.conj g).toMonoidHom : Set G)) = Set.univ

/-- The commutator used by Zel'manov. -/
def zelmanovCommutator {G : Type*} [Group G] (x y : G) : G :=
  x⁻¹ * y⁻¹ * x * y

/-- Zel'manov's words v₁ = x₁ and vₙ₊₁ = [[xₙ₊₁, vₙ], vₙ], evaluated in G. The value at 0 is not
used. -/
def zelmanovWord {G : Type*} [Group G] (x : ℕ → G) : ℕ → G
  | 0 => 1
  | 1 => x 1
  | n + 2 => zelmanovCommutator
      (zelmanovCommutator (x (n + 2)) (zelmanovWord x (n + 1))) (zelmanovWord x (n + 1))

/-- The group satisfies the law vₙ = 1. -/
def SatisfiesZelmanovLaw (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∀ x : ℕ → G, zelmanovWord x n = 1

/-- One direction of a theorem of Zel'manov (1993): for each prime p there is n ≥ 1 such that every
locally finite group of exponent p satisfies the law vₙ = 1. -/
def Zelmanov : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ n ≥ 1, ∀ (G : Type u) [Group G],
      (∀ H : Subgroup G, H.FG → Finite H) →
      Monoid.exponent G = p →
      SatisfiesZelmanovLaw G n

/-- Let p be prime. In a group with x^p = 1 for every x that satisfies the law vₙ = 1 for some
n ≥ 1, every abelian subgroup whose conjugates cover the group is the whole group. -/
theorem eq_top_of_satisfiesZelmanovLaw
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G]
    (hexp : ∀ x : G, x ^ p = 1)
    (hlaw : ∃ n ≥ 1, SatisfiesZelmanovLaw G n)
    (A : Subgroup G) (hA : IsMulCommutative A)
    (hcover : (⋃ g : G, (A.map (MulAut.conj g).toMonoidHom : Set G)) = Set.univ) :
    A = ⊤ := by
  sorry

/-- The answer to Kourovka Notebook 18.55(b) is no, assuming Zel'manov's theorem. -/
theorem not_kourovka_18_55_ii (hZ : Zelmanov.{0}) :
    ¬ ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ IsPGroup p G ∧
        (∀ H : Subgroup G, H.FG → Finite H) ∧
        Monoid.exponent G = p ∧ IsUnionOfConjugatesOfAbelian G := by
  sorry

/-- The answer to Question 2 of Cutolo, Smith and Wiegold (2005) is yes, assuming Zel'manov's
theorem: a locally finite p-group that is the union of the conjugates of an elementary abelian
subgroup H is equal to H. -/
theorem cutolo_smith_wiegold_question_2 (hZ : Zelmanov.{u})
    (p : ℕ) (hp : p.Prime) (G : Type u) [Group G]
    (_hpgroup : IsPGroup p G)
    (hfin : ∀ K : Subgroup G, K.FG → Finite K)
    (H : Subgroup G)
    (helem : IsMulCommutative H ∧ ∀ h : H, h ^ p = 1)
    (hcover : (⋃ g : G, (H.map (MulAut.conj g).toMonoidHom : Set G)) = Set.univ) :
    H = ⊤ := by
  sorry

end Kourovka.«18.55»
