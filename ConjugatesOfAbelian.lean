module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

/-!
# Covering a group of exponent p by the conjugates of an abelian subgroup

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

/-- If r! is invertible and (P - 1)^r = 0 for every partial product P of T₁, …, Tᵣ, then the product
of all Tᵢ - 1 is zero. -/
private theorem prod_sub_one_eq_zero {R : Type*} [CommRing R] (r : ℕ)
    (hr : IsUnit (r.factorial : R))
    (T : Fin r → R) (hT : ∀ S : Finset (Fin r), (∏ i ∈ S, T i - 1) ^ r = 0) :
    ∏ i, (T i - 1) = 0 := by
  let U : R := ∑ m ∈ Finset.range (r + 1),
    ((-1) ^ (r - m) * (r.choose m : R)) * ∏ i, ∑ j ∈ Finset.range m, T i ^ j
  have hnil (i : Fin r) : IsNilpotent (T i - 1) := ⟨r, by simpa using hT {i}⟩
  have hU : IsUnit U := by
    rw [← IsNilpotent.isUnit_quotient_mk_iff (I := Ideal.span (Set.range fun i ↦ T i - 1))]
    · have h1 (i : Fin r) :
          Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ T i - 1)) (T i) = 1 := by
        rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
        exact Ideal.subset_span ⟨i, rfl⟩
      have h2 := congrFun (fwdDiff_iter_eq_factorial (R := R) (n := r)) 0
      rw [fwdDiff_iter_eq_sum_shift] at h2
      convert hr.map (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ T i - 1))) using 1
      rw [show (r.factorial : R) = (r.factorial : R → R) 0 from rfl, ← h2]
      simp [U, h1]
    · refine (Ideal.FG.isNilpotent_iff_le_nilradical
        (Submodule.fg_span (Set.finite_range _))).2 (Ideal.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact mem_nilradical.2 (hnil i)
  have key : U * ∏ i, (T i - 1) = 0 := by
    calc U * ∏ i, (T i - 1)
        = ∑ m ∈ Finset.range (r + 1), ((-1) ^ (r - m) * (r.choose m : R)) *
            ∏ i, (T i ^ m - 1) := by
          simp only [U, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          simp only [geom_sum_mul]
      _ = ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
            (-1) ^ S.card * (∏ i ∈ Finset.univ \ S, T i - 1) ^ r := by
          simp only [Finset.prod_sub, Finset.mul_sum, sub_eq_add_neg (∏ i ∈ _, _), add_pow]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Finset.prod_const_one, Finset.prod_pow]
          ring
      _ = 0 := by simp [hT]
  exact (hU.mul_right_eq_zero).1 key

/-- If 1 + c + ⋯ + c^(p-1) acts as zero for every c in an abelian group C, then so does every
product of p - 1 factors 1 - c. -/
private theorem prod_one_sub_eq_zero (p : ℕ) [Fact p.Prime] {C V : Type*}
    [CommGroup C] [AddCommGroup V]
    [Module (ZMod p) V] (φ : C →* Module.End (ZMod p) V)
    (hφ : ∀ c, ∑ i ∈ Finset.range p, φ c ^ i = 0) (l : List C) (hl : l.length = p - 1) :
    (l.map fun a ↦ 1 - φ a).prod = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c : Fin (p - 1) → C, l = List.ofFn c := by
    rw [← hl]
    exact ⟨l.get, (List.ofFn_get l).symm⟩
  let F := MonoidAlgebra.lift (ZMod p) (Module.End (ZMod p) V) C φ
  have hg (a : C) : F (MonoidAlgebra.of (ZMod p) C a) = φ a := by simp [F]
  let I : Ideal (MonoidAlgebra (ZMod p) C) := RingHom.ker F
  have hF : ∏ i, (1 - MonoidAlgebra.of (ZMod p) C (c i)) ∈ I := by
    simp only [← neg_sub (MonoidAlgebra.of (ZMod p) C _) 1, Finset.prod_neg]
    refine I.mul_mem_left _ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_prod, map_sub, map_one]
    apply prod_sub_one_eq_zero
    · have : IsUnit (((p - 1).factorial : ℕ) : ZMod p) := by
        rw [ZMod.isUnit_iff_coprime]
        exact ((Fact.out : p.Prime).coprime_factorial_of_lt
          (Nat.sub_one_lt (Fact.out : p.Prime).ne_zero)).symm
      have h := this.map (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) C ⧸ I))
      rwa [map_natCast] at h
    · intro S
      simp only [← map_prod, ← map_one (Ideal.Quotient.mk I), ← map_sub, ← map_pow]
      rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
      have h1 := Polynomial.cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p) (p := p) (n := 1)
        (by simpa using (Fact.out : p.Prime).one_lt.ne')
      rw [one_mul, Polynomial.cyclotomic_prime, Polynomial.cyclotomic_one] at h1
      have h2 := congrArg (Polynomial.aeval (φ (∏ i ∈ S, c i))) h1
      simp only [map_sum, map_pow, map_sub, Polynomial.aeval_X, map_one, hφ] at h2
      rw [map_pow, map_sub, hg, map_one, ← h2]
  have := RingHom.mem_ker.1 hF
  rw [← List.prod_ofFn, ← AlgHom.coe_toRingHom, map_list_prod] at this
  rw [← this, List.map_ofFn, List.map_ofFn]
  congr 2
  funext i
  simp [F]

/-- In a group of exponent p, commutating an element of an abelian normal subgroup with p - 1
elements of an abelian subgroup gives 1. -/
private theorem foldl_commutator_eq_one (p : ℕ) [Fact p.Prime] {Q : Type*} [Group Q]
    (hexp : ∀ x : Q, x ^ p = 1)
    (X B : Subgroup Q) [X.Normal] [IsMulCommutative X] [IsMulCommutative B]
    (l : List B) (hl : l.length = p - 1) (x : X) :
    l.foldl (fun (y : Q) (a : B) ↦ ⁅y, (a : Q)⁆) (x : Q) = 1 := by
  let _ : Module (ZMod p) (Additive X) := AddCommGroup.zmodModule (n := p) fun v ↦
    Additive.toMul.injective (Subtype.ext (hexp _))
  let φ : B →* Module.End (ZMod p) (Additive X) :=
    { toFun := fun b ↦ AddMonoidHom.toZModLinearMap p
        (MonoidHom.toAdditive (MulAut.conjNormal (b : Q) : X ≃* X).toMonoidHom)
      map_one' := by ext v; simp
      map_mul' := fun a b ↦ by ext v; simp }
  have hφ (b : B) (v : X) : ((φ b (Additive.ofMul v)).toMul : Q) = b * v * (b : Q)⁻¹ := rfl
  have hφ' (b : B) (v : Additive X) : ((φ b v).toMul : Q) = b * (v.toMul : Q) * (b : Q)⁻¹ := rfl
  have hsum (b : B) (v : Additive X) (n : ℕ) : ((v.toMul : Q) * b) ^ n =
      (((∑ i ∈ Finset.range n, φ b ^ i) v).toMul : Q) * (b : Q) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ih, geom_sum_succ]
      simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self, toMul_add,
        Subgroup.coe_mul, hφ']
      have hc := congrArg (Subtype.val) (mul_comm' (v.toMul)
        ((φ b ((∑ i ∈ Finset.range n, φ b ^ i) v)).toMul))
      simp only [Subgroup.coe_mul, hφ'] at hc
      rw [← hc, pow_succ']
      group
  have h0 := prod_one_sub_eq_zero p φ (fun b ↦ by
    ext v
    have h := hsum b v p
    rw [hexp, hexp, mul_one] at h
    exact h.symm) l.reverse (by simpa using hl)
  have hfold (l : List B) (v : Additive X) :
      l.foldl (fun (y : Q) (a : B) ↦ ⁅y, (a : Q)⁆) (v.toMul : Q) =
      (((l.reverse.map fun a ↦ 1 - φ a).prod v).toMul : Q) := by
    induction l generalizing v with
    | nil => simp
    | cons a l ih =>
      have : ⁅(v.toMul : Q), (a : Q)⁆ = (((1 - φ a) v).toMul : Q) := by
        simp [commutatorElement_def, hφ', div_eq_mul_inv, mul_assoc]
      rw [List.foldl_cons, this, ih]
      simp
  have := hfold l (Additive.ofMul x)
  rw [h0] at this
  simpa using this

/-- In a group of exponent p, commutating an element of a normal subgroup X with p - 1 elements
of an abelian subgroup lands in the derived subgroup of X. -/
private theorem foldl_commutator_mem (p : ℕ) [Fact p.Prime] {H : Type*} [Group H]
    (hexp : ∀ x : H, x ^ p = 1) (X B : Subgroup H) [X.Normal] [IsMulCommutative B]
    (l : List H) (hB : ∀ a ∈ l, a ∈ B) (hl : l.length = p - 1) (x : H) (hx : x ∈ X) :
    l.foldl (fun x a ↦ ⁅x, a⁆) x ∈ ⁅X, X⁆ := by
  let f := QuotientGroup.mk' ⁅X, X⁆
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have : (X.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have : IsMulCommutative (X.map f) := by
    rw [← Subgroup.commutator_self_eq_bot_iff, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  have h := foldl_commutator_eq_one p
    (fun y ↦ by obtain ⟨y, rfl⟩ := hf y; rw [← map_pow, hexp, map_one])
    (X.map f) (B.map f) (l.pmap (fun a ha ↦ ⟨f a, Subgroup.mem_map_of_mem f ha⟩) hB)
    (by simpa using hl) ⟨f x, Subgroup.mem_map_of_mem f hx⟩
  have hfold (l : List H) (hB : ∀ a ∈ l, a ∈ B) (x : H) :
      (l.pmap (fun a ha ↦ (⟨f a, Subgroup.mem_map_of_mem f ha⟩ : B.map f)) hB).foldl
        (fun (y : H ⧸ ⁅X, X⁆) (a : B.map f) ↦ ⁅y, (a : H ⧸ ⁅X, X⁆)⁆) (f x) =
        f (l.foldl (fun x a ↦ ⁅x, a⁆) x) := by
    induction l generalizing x with
    | nil => rfl
    | cons a l ih => simp [← map_commutatorElement, ih]
  rw [hfold l hB x] at h
  exact (QuotientGroup.eq_one_iff _).1 h

/-- The join of fewer than 2^j abelian normal subgroups has trivial j-th derived subgroup. -/
private theorem iterate_commutator_iSup_eq_bot {G ι : Type*} [Group G] (s : Finset ι)
    (N : ι → Subgroup G) (hN : ∀ i ∈ s, (N i).Normal) (hab : ∀ i ∈ s, ⁅N i, N i⁆ = ⊥)
    (j : ℕ) (hj : s.card < 2 ^ j) :
    (fun K : Subgroup G ↦ ⁅K, K⁆)^[j] (⨆ i ∈ s, N i) = ⊥ := by
  classical
  let L (j : ℕ) : Subgroup G := ⨆ S ∈ s.powerset.filter (2 ^ j ≤ ·.card), ⨅ i ∈ S, N i
  have hnI (S) (hS : S ⊆ s) : (⨅ i ∈ S, N i).Normal :=
    Subgroup.normal_iInf_normal fun i ↦ Subgroup.normal_iInf_normal fun hi ↦ hN i (hS hi)
  have hnL (j) : (L j).Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    have h : L j ≤ (L j).comap (MulAut.conj g).toMonoidHom := by
      refine iSup₂_le fun S hS x hx ↦ ?_
      exact le_iSup₂ (f := fun S (_ : S ∈ s.powerset.filter (2 ^ j ≤ ·.card)) ↦ ⨅ i ∈ S, N i) S hS
        ((hnI S (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1)).conj_mem x hx g)
    exact h hx
  have hle (A B K : Subgroup G) [K.Normal] : ⁅A, B⁆ ≤ K ↔
      A ≤ (Subgroup.centralizer (B.map (QuotientGroup.mk' K) : Set (G ⧸ K))).comap
        (QuotientGroup.mk' K) := by
    rw [← Subgroup.map_le_iff_le_comap, ← Subgroup.commutator_eq_bot_iff_le_centralizer,
      ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hstep (j) : ⁅L j, L j⁆ ≤ L (j + 1) := by
    have := hnL (j + 1)
    rw [hle]
    refine iSup₂_le fun S hS ↦ ?_
    rw [← hle, Subgroup.commutator_comm, hle]
    refine iSup₂_le fun T hT ↦ ?_
    rw [← hle]
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS hT
    have := hnI S hS.1
    have := hnI T hT.1
    by_cases hd : Disjoint S T
    · refine le_trans ?_ (le_iSup₂_of_le (S ∪ T) ?_ le_rfl)
      · refine le_iInf₂ fun i hi ↦ ?_
        rcases Finset.mem_union.1 hi with h | h
        · exact (Subgroup.commutator_le_right _ _).trans (iInf₂_le i h)
        · exact (Subgroup.commutator_le_left _ _).trans (iInf₂_le i h)
      · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_union_of_disjoint hd]
        exact ⟨Finset.union_subset hS.1 hT.1, by rw [pow_succ]; omega⟩
    · obtain ⟨i, hiS, hiT⟩ := Finset.not_disjoint_iff.1 hd
      refine le_trans (Subgroup.commutator_mono (iInf₂_le i hiT) (iInf₂_le i hiS)) ?_
      rw [hab i (hS.1 hiS)]
      exact bot_le
  have hall (j) : (fun K : Subgroup G ↦ ⁅K, K⁆)^[j] (⨆ i ∈ s, N i) ≤ L j := by
    induction j with
    | zero =>
      refine iSup₂_le fun i hi ↦ le_iSup₂_of_le {i} (by simp [hi]) (by simp)
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Subgroup.commutator_mono ih ih).trans (hstep j)
  rw [eq_bot_iff]
  refine (hall j).trans (iSup₂_le fun S hS ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS
  have := Finset.card_le_card hS.1
  omega

/-- If the conjugates of a proper abelian subgroup A cover G, there are nontrivial iterated
commutators [t, a₁, …, aₙ] with aᵢ in A, for every n. -/
private theorem exists_foldl_commutator_ne_one {G : Type*} [Group G] {A : Subgroup G}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hcover : ∀ x : G, ∃ g, ∃ a ∈ A, x = g * a * g⁻¹) (hne : A ≠ ⊤) (n : ℕ) :
    ∃ (t : G) (l : List G), l.length = n ∧ (∀ a ∈ l, a ∈ A) ∧
      l.foldl (fun x a ↦ ⁅x, a⁆) t ≠ 1 := by
  have habs (y b : G) (hb : b ∈ A) (l : List G) (hl : ∀ a ∈ l, a ∈ A) : ∃ a ∈ A,
      l.foldl (fun x a ↦ ⁅x, a⁆) (y * b) = l.foldl (fun x a ↦ ⁅x, a⁆) y * a := by
    cases l with
    | nil => exact ⟨b, hb, rfl⟩
    | cons a l =>
      refine ⟨1, A.one_mem, ?_⟩
      have h : ⁅y * b, a⁆ = ⁅y, a⁆ := by
        have := hA b hb a (hl a (by simp))
        simp only [commutatorElement_def, mul_inv_rev]
        rw [show y * b * a = y * (b * a) by group, this]
        group
      simp [h]
  have hz (n : ℕ) (z : G) : ∃ (t : G) (l : List G), l.length = n ∧ (∀ a ∈ l, a ∈ A) ∧
      ∃ a ∈ A, z = l.foldl (fun x a ↦ ⁅x, a⁆) t * a := by
    induction n with
    | zero => exact ⟨z, [], rfl, by simp, 1, A.one_mem, by simp⟩
    | succ n ih =>
      obtain ⟨t, l, hl, hlA, a, ha, rfl⟩ := ih
      obtain ⟨g, b, hb, rfl⟩ := hcover t
      obtain ⟨a', ha', h⟩ := habs ⁅g, b⁆ b hb l hlA
      refine ⟨g, b :: l, by simp [hl], by simpa [hb] using hlA, a' * a, A.mul_mem ha' ha, ?_⟩
      rw [List.foldl_cons, ← mul_assoc, ← h]
      simp [commutatorElement_def]
  obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
    by_contra! h
    exact hne ((Subgroup.eq_top_iff' A).2 h)
  obtain ⟨g, a₀, ha₀, rfl⟩ := hcover x
  obtain ⟨t, l, hl, hlA, a, ha, rfl⟩ := hz n g
  refine ⟨t, l, hl, hlA, fun h ↦ hx ?_⟩
  rw [h, one_mul]
  exact A.mul_mem (A.mul_mem ha ha₀) (A.inv_mem ha)

private theorem map_zelmanovWord {G H : Type*} [Group G] [Group H] (f : G →* H) (x : ℕ → G)
    (n : ℕ) : f (zelmanovWord x n) = zelmanovWord (fun i ↦ f (x i)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [zelmanovWord]
  | one => simp [zelmanovWord]
  | more n _ ih => simp [zelmanovWord, zelmanovCommutator, ih]

private theorem zelmanovWord_congr {G : Type*} [Group G] {x y : ℕ → G} (n : ℕ)
    (h : ∀ i ≤ n, x i = y i) : zelmanovWord x n = zelmanovWord y n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => exact h 1 le_rfl
  | more n _ ih =>
    simp only [zelmanovWord]
    rw [ih fun i hi ↦ h i (by omega), h (n + 2) le_rfl]

/-- Commutating an element of a normal subgroup N with j(p - 1) elements of an abelian subgroup
lands in the j-th derived subgroup of N. -/
private theorem foldl_commutator_mem_iterate (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (hexp : ∀ x : G, x ^ p = 1) (N B : Subgroup G) [N.Normal] [IsMulCommutative B] (j : ℕ) (x : G)
    (hx : x ∈ N) (l : List G) (hB : ∀ a ∈ l, a ∈ B) (hl : l.length = j * (p - 1)) :
    l.foldl (fun x a ↦ ⁅x, a⁆) x ∈ (fun K : Subgroup G ↦ ⁅K, K⁆)^[j] N := by
  have hn (i : ℕ) : ((fun K : Subgroup G ↦ ⁅K, K⁆)^[i] N).Normal := by
    induction i with
    | zero => assumption
    | succ i ih => rw [Function.iterate_succ_apply']; infer_instance
  induction j generalizing l with
  | zero => simpa [List.eq_nil_of_length_eq_zero (by simpa using hl)] using hx
  | succ j ih =>
    have := hn j
    rw [← List.take_append_drop (j * (p - 1)) l, List.foldl_append, Function.iterate_succ_apply']
    refine foldl_commutator_mem p hexp _ B _ (fun a ha ↦ hB a (List.mem_of_mem_drop ha)) ?_ _
      (ih _ (fun a ha ↦ hB a (List.mem_of_mem_take ha)) ?_)
    · rw [List.length_drop, hl, add_mul, one_mul, Nat.add_sub_cancel_left]
    · rw [List.length_take, hl, add_mul, one_mul, Nat.min_eq_left (Nat.le_add_right _ _)]

private theorem commutator_closure_self_eq_bot {G : Type*} [Group G] {S : Set G}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ⁅Subgroup.closure S, Subgroup.closure S⁆ = ⊥ := by
  rw [Subgroup.commutator_self_eq_bot_iff]
  exact Subgroup.isMulCommutative_closure fun x hx y hy _ ↦ hS x hx y hy

/-- If every commutator of sequences is a product of sequences in S, then every commutator in G is a
product of a bounded number of their entries and inverses. -/
private theorem exists_width {G : Type u} [Group G] (S : Set (ℕ → G)) (T : Set G)
    (hST : ∀ x ∈ S, ∀ i, x i ∈ T)
    (h : ∀ x y : ℕ → G, ⁅x, y⁆ ∈ Subgroup.closure S) :
    ∃ k, ∀ x y : G, ∃ l : List G, l.length ≤ k ∧ (∀ u ∈ l, u ∈ T ∨ u⁻¹ ∈ T) ∧
      l.prod = ⁅x, y⁆ := by
  by_contra! hk
  choose x y hxy using hk
  have h1 := h x y
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h1
  obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure h1
  refine hxy l.length (l.map fun z ↦ z l.length) (by simp) ?_ ?_
  · simp only [List.mem_map]
    rintro _ ⟨z, hz, rfl⟩
    exact (hl z hz).imp (hST z · _) (hST z⁻¹ · _)
  · have := congrArg (Pi.evalMonoidHom (fun _ ↦ G) l.length) hprod
    rwa [map_list_prod, map_commutatorElement] at this

/-- The case where every commutator is a product of at most k elements, each commuting with all its
conjugates. -/
private theorem eq_top_of_width (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (hexp : ∀ x : G, x ^ p = 1) (T : Set G)
    (hT : ∀ u ∈ T, ∀ g, Commute (g * u * g⁻¹) u)
    (k : ℕ) (hk : ∀ x y : G, ∃ l : List G, l.length ≤ k ∧ (∀ u ∈ l, u ∈ T ∨ u⁻¹ ∈ T) ∧
      l.prod = ⁅x, y⁆)
    (A : Subgroup G) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hcover : ∀ x : G, ∃ g, ∃ a ∈ A, x = g * a * g⁻¹) : A = ⊤ := by
  classical
  by_contra hne
  obtain ⟨t, l, hl, hlA, hne1⟩ := exists_foldl_commutator_ne_one hA hcover hne (k * (p - 1) + 1)
  obtain ⟨g, a, ha, ht⟩ := hcover t
  obtain ⟨L, hLk, hLT, hLp⟩ := hk g a
  let N : Subgroup G := ⨆ u ∈ L.toFinset, Subgroup.normalClosure {u}
  have hN : N.Normal := Subgroup.biSup_normal (L.toFinset : Set G) _ fun _ _ ↦ inferInstance
  have hgN : ⁅g, a⁆ ∈ N := hLp ▸ Subgroup.list_prod_mem _ fun u hu ↦
    Subgroup.mem_iSup_of_mem u (Subgroup.mem_iSup_of_mem (List.mem_toFinset.2 hu)
      (Subgroup.subset_normalClosure rfl))
  have hbot := iterate_commutator_iSup_eq_bot L.toFinset (fun u ↦ Subgroup.normalClosure {u})
    (fun _ _ ↦ inferInstance) (fun u hu ↦ by
      have hu' (g : G) : Commute (g * u * g⁻¹) u := by
        rcases hLT u (List.mem_toFinset.1 hu) with h | h
        · exact hT u h g
        · simpa [mul_assoc] using (hT _ h g).inv_inv
      refine commutator_closure_self_eq_bot fun x hx y hy ↦ ?_
      simp only [Group.conjugatesOfSet, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left,
        conjugatesOf, Set.mem_ofPred_eq, isConj_iff] at hx hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      have := (hu' (b⁻¹ * a)).map (MulAut.conj b)
      simpa [mul_assoc, Commute, SemiconjBy] using this) k
    ((L.toFinset_card_le.trans hLk).trans_lt k.lt_two_pow_self)
  obtain _ | ⟨b, l⟩ := l
  · simp at hl
  have hb := hlA b (by simp)
  have htN : ⁅t, b⁆ ∈ N := by
    have : ⁅t, b⁆ = ⁅g, a⁆ * (b * ⁅g, a⁆⁻¹ * b⁻¹) := by
      have h : a * b * a⁻¹ = b := by rw [hA a ha b hb, mul_inv_cancel_right]
      rw [show t = ⁅g, a⁆ * a by rw [ht, commutatorElement_def, inv_mul_cancel_right]]
      calc ⁅⁅g, a⁆ * a, b⁆ = ⁅g, a⁆ * (a * b * a⁻¹) * ⁅g, a⁆⁻¹ * b⁻¹ := by
            rw [commutatorElement_def]; group
        _ = _ := by rw [h]; group
    exact this ▸ N.mul_mem hgN (hN.conj_mem _ (N.inv_mem hgN) b)
  have : IsMulCommutative A := ⟨⟨fun a b ↦ Subtype.ext (hA _ a.2 _ b.2)⟩⟩
  have h := foldl_commutator_mem_iterate p hexp N A k _ htN l
    (fun a ha ↦ hlA a (List.mem_cons_of_mem _ ha)) (by simpa using hl)
  exact hne1 (Subgroup.mem_bot.1 (hbot ▸ h))

/-- The main theorem, by induction on the index of the law. -/
private theorem eq_top_of_zelmanovWord (p : ℕ) [Fact p.Prime] (n : ℕ) {G : Type u} [Group G]
    (hexp : ∀ x : G, x ^ p = 1) (hlaw : ∀ x : ℕ → G, zelmanovWord x (n + 1) = 1)
    (A : Subgroup G) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hcover : ∀ x : G, ∃ g, ∃ a ∈ A, x = g * a * g⁻¹) : A = ⊤ := by
  induction n generalizing G with
  | zero =>
    exact (Subgroup.eq_top_iff' A).2 fun x ↦ (show x = 1 from hlaw fun _ ↦ x).symm ▸ A.one_mem
  | succ n ih =>
    let val (K : Type u) [Group K] : Set K := Set.range fun x : ℕ → K ↦ zelmanovWord x (n + 1)
    have hval : ∀ u ∈ val G, ∀ g, Commute (g * u * g⁻¹) u := by
      rintro _ ⟨x, rfl⟩ g
      have h := hlaw (Function.update x (n + 2) g⁻¹)
      simp only [zelmanovWord, Function.update_self] at h
      rw [zelmanovWord_congr (y := x) (n + 1) fun i hi ↦
        Function.update_of_ne (by omega) _ _] at h
      dsimp only
      generalize zelmanovWord x (n + 1) = u at h
      simp only [zelmanovCommutator] at h
      have h1 : Commute (g⁻¹⁻¹ * u⁻¹ * g⁻¹ * u) u := by
        have := congrArg (fun z ↦ u * (g⁻¹⁻¹ * u⁻¹ * g⁻¹ * u) * z) h
        simpa [mul_assoc, Commute, SemiconjBy] using this
      have h2 := (h1.mul_left (Commute.refl u).inv_left).inv_left
      simpa [mul_assoc] using h2
    have hP : ∀ x y : ℕ → G, ⁅x, y⁆ ∈ Subgroup.closure (val (ℕ → G)) := by
      let V := Subgroup.normalClosure (val (ℕ → G))
      have hV : V ≤ Subgroup.closure (val (ℕ → G)) := by
        refine Subgroup.closure_mono fun z hz ↦ ?_
        simp only [Group.conjugatesOfSet, Set.mem_iUnion, conjugatesOf, Set.mem_ofPred_eq,
          isConj_iff] at hz
        obtain ⟨_, ⟨x, rfl⟩, c, rfl⟩ := hz
        exact ⟨_, (map_zelmanovWord (MulAut.conj c).toMonoidHom x (n + 1)).symm⟩
      let f := QuotientGroup.mk' V
      have hf : Function.Surjective f := QuotientGroup.mk'_surjective V
      let AP : Subgroup (ℕ → G) := Subgroup.pi Set.univ fun _ ↦ A
      have hAP : ∀ a ∈ AP, ∀ b ∈ AP, a * b = b * a := fun a ha b hb ↦
        funext fun i ↦ hA _ (ha i trivial) _ (hb i trivial)
      have htop := ih (G := (ℕ → G) ⧸ V)
        (fun x ↦ by
          obtain ⟨x, rfl⟩ := hf x
          rw [← map_pow, show x ^ p = 1 from funext fun i ↦ hexp _, map_one])
        (fun x ↦ by
          choose y hy using fun i ↦ hf (x i)
          rw [← funext hy, ← map_zelmanovWord]
          exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨y, rfl⟩))
        (AP.map f)
        (by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          rw [← map_mul, hAP a ha b hb, map_mul])
        (fun x ↦ by
          obtain ⟨x, rfl⟩ := hf x
          choose g a ha h using fun i ↦ hcover (x i)
          exact ⟨f g, f a, Subgroup.mem_map_of_mem f fun i _ ↦ ha i, by
            rw [← map_inv, ← map_mul, ← map_mul]; exact congrArg f (funext h)⟩)
      intro x y
      apply hV
      rw [← QuotientGroup.ker_mk' V, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      obtain ⟨a, ha, h1⟩ := (htop ▸ Subgroup.mem_top (f x) : f x ∈ AP.map f)
      obtain ⟨b, hb, h2⟩ := (htop ▸ Subgroup.mem_top (f y) : f y ∈ AP.map f)
      change f x * f y = f y * f x
      rw [← h1, ← h2, ← map_mul, hAP a ha b hb, map_mul]
    obtain ⟨k, hk⟩ := exists_width (val (ℕ → G)) (val G) (by
      rintro _ ⟨x, rfl⟩ i
      exact ⟨fun m ↦ x m i, (map_zelmanovWord (Pi.evalMonoidHom _ i) x (n + 1)).symm⟩) hP
    exact eq_top_of_width p hexp (val G) hval k hk A hA hcover

/-- Let p be prime. In a group with x^p = 1 for every x that satisfies the law vₙ = 1 for some
n ≥ 1, every abelian subgroup whose conjugates cover the group is the whole group. -/
theorem eq_top_of_satisfiesZelmanovLaw
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G]
    (hexp : ∀ x : G, x ^ p = 1)
    (hlaw : ∃ n ≥ 1, SatisfiesZelmanovLaw G n)
    (A : Subgroup G) (hA : IsMulCommutative A)
    (hcover : (⋃ g : G, (A.map (MulAut.conj g).toMonoidHom : Set G)) = Set.univ) :
    A = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn, hlaw⟩ := hlaw
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine eq_top_of_zelmanovWord p n hexp hlaw A (fun a ha b hb ↦ setLike_mul_comm ha hb)
    fun x ↦ ?_
  obtain ⟨g, a, ha, h⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x)
  exact ⟨g, a, ha, h.symm⟩

/-- The answer to Kourovka Notebook 18.55(b) is no, assuming Zel'manov's theorem. -/
theorem not_kourovka_18_55_ii (hZ : Zelmanov.{0}) :
    ¬ ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ IsPGroup p G ∧
        (∀ H : Subgroup G, H.FG → Finite H) ∧
        Monoid.exponent G = p ∧ IsUnionOfConjugatesOfAbelian G := by
  rintro ⟨p, G, _, hp, -, hfin, hexp, A, hne, hA, hcover⟩
  obtain ⟨n, hn, hlaw⟩ := hZ p hp
  exact hne (eq_top_of_satisfiesZelmanovLaw p hp G
    (fun x ↦ hexp ▸ Monoid.pow_exponent_eq_one x) ⟨n, hn, hlaw G hfin hexp⟩ A hA hcover)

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
  have hexp (x : G) : x ^ p = 1 := by
    obtain ⟨g, a, ha, rfl⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x)
    rw [← map_pow, show a ^ p = 1 from congrArg Subtype.val (helem.2 ⟨a, ha⟩), map_one]
  rcases (Nat.dvd_prime hp).1 (Monoid.exponent_dvd_of_forall_pow_eq_one hexp) with h | h
  · have := Monoid.exp_eq_one_iff.1 h
    exact Subsingleton.elim _ _
  · obtain ⟨n, hn, hlaw⟩ := hZ p hp
    exact eq_top_of_satisfiesZelmanovLaw p hp G hexp ⟨n, hn, hlaw G hfin h⟩ H helem.1 hcover

end Kourovka.«18.55»
