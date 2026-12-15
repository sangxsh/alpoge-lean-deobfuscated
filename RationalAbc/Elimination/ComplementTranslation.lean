import Mathlib.Algebra.MvPolynomial.Supported
import RationalAbc.Elimination.IdealPowerDescent
import RationalAbc.Certificates.Derivative
import RationalAbc.Elimination.ClosedSupportDerivative

/-!
# Translation on the complement of a downward-closed coordinate support

Project 11, P.M36572, P.M00775 and P.M90124. Original mathematics:
Alpöge–Anonymous–Claude. Restrict the outer variables of the Witt addition
expansion to the complement of S. The source proof establishes the base,
strict leading-weight, and total-weight bounds using slot-degree additivity.
The two variable/constant coefficient steps use the accepted standalone
carry and evaluation API. No new hypotheses are introduced.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 42–46
structure ComplementShift {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) : Prop where
  base : ∀ v ∉ Set.range f, τ (X v) = C (X v)
  lead : ∀ v, ∀ β ∈ (τ (X (f v)) - X v).support, weight (w ∘ f) β < w (f v)
  total : ∀ Q y, NaturalWeightBound w Q y → ∀ β, ∀ a ∈ ((τ Q).coeff β).support, weight w a + weight (w ∘ f) β ≤ y

-- Project 11 · P.M00775 · lines 22–26
def TranslationOnComplement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (WittCoordIdx (constantDepth r n))), ClosedCoordinateSupport S →
    ∃ τ : WittCoordinatePolynomial K (constantDepth r n) →ₐ[K] MvPolynomial {v // v ∉ S} (WittCoordinatePolynomial K (constantDepth r n)),
      ComplementShift (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = wittDerivative p K (β.mapDomain Subtype.val) Q

-- Project 11 · P.M36572 · lines 9–24
private theorem coeff_killCompl_mapDomain {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have hne : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hne]
  | add G H hG hH => simp [hG, hH]

-- Project 11 · P.M36572 · lines 26–29
theorem weight_mapDomain {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

-- Project 11 · P.M36572 · lines 31–36
private theorem weight_eq_sum_slotDegree (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : WittMultiIndex dep) :
    weight (fun v : WittCoordIdx dep => p ^ v.1.2) a = ∑ l, slotDegree p a l := by
  simp only [slotDegree, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

-- Project 11 · P.M36572 · lines 38–43
private theorem weight_add_of_slotDegree_add (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : WittMultiIndex dep}
    (h : slotDegree p b = slotDegree p a + slotDegree p c) :
    weight (fun v : WittCoordIdx dep => p ^ v.1.2) b =
      weight (fun v : WittCoordIdx dep => p ^ v.1.2) a + weight (fun v : WittCoordIdx dep => p ^ v.1.2) c := by
  rw [weight_eq_sum_slotDegree, weight_eq_sum_slotDegree, weight_eq_sum_slotDegree, h, ← Finset.sum_add_distrib]
  rfl

-- Project 11 · P.M36572 · lines 45–48
private theorem pow_le_slotDegree_of_ne_zero (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : WittMultiIndex dep} {u : WittCoordIdx dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ slotDegree p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : WittCoordIdx dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [slotDegree] using h

-- Project 11 · P.M36572 · lines 50–52
private theorem slotDegree_single_one (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : WittCoordIdx dep) (l : ι) :
    slotDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [slotDegree, weight_single]

-- Project 11 · P.M36572 · lines 54–59
private theorem slotDegree_of_variable_derivative {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : WittMultiIndex dep} {v : WittCoordIdx dep} (ha : a ∈ (wittDerivative p K I (X v)).support) :
    slotDegree p (Finsupp.single v 1) = slotDegree p a + slotDegree p I := by
  obtain ⟨b, hb, e⟩ := support_derivative ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

-- Project 11 · P.M36572 · lines 61–63
private def expandOnComplement (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (WittCoordIdx dep)) :
    WittCoordinatePolynomial K dep →ₐ[K] MvPolynomial {v // v ∉ S} (WittCoordinatePolynomial K dep) :=
  ((killCompl (R := WittCoordinatePolynomial K dep) Subtype.val_injective).restrictScalars K).comp (expandAtSum p dep K)

-- Project 11 · P.M36572 · lines 65–68
private theorem coeff_expandOnComplement {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (WittCoordIdx dep)) (Q : WittCoordinatePolynomial K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (expandOnComplement p K S Q).coeff β = wittDerivative p K (β.mapDomain Subtype.val) Q :=
  coeff_killCompl_mapDomain _ _ _

-- Project 11 · P.M44118 · lines 55–62, 86–89, 168–169 · adapted
-- Evaluate the inner polynomial at the zero Witt family, as in the original.
private theorem constantCoeff_wittDerivative {p : ℕ} [Fact p.Prime] {ι : Type}
    {dep : ι → ℕ} {K : Type} [CommRing K] (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep) :
    constantCoeff (wittDerivative p K I Q) = Q.coeff I := by
  have hzero : evalWitt K dep (0 : WittFamily p ι K) = aeval (0 : WittCoordIdx dep → K) := by
    refine algHom_ext fun v => ?_
    rw [evalWitt_X, aeval_X]
    exact WittVector.zero_coeff _ _ _
  have hmap : mapFamily (C : K →+* WittCoordinatePolynomial K dep)
      (0 : WittFamily p ι K) = 0 := by
    funext l
    exact _root_.map_zero (WittVector.map (C : K →+* WittCoordinatePolynomial K dep))
  have h := evalWitt_derivative (p := p) (0 : WittFamily p ι K) I Q
  rw [hmap, zero_add, evalWitt_variables, hzero, aeval_zero] at h
  exact h.symm

-- Project 11 · P.M36572 · lines 70–132 · adapted
theorem translation_on_complement : TranslationOnComplement := by
  intro p _ K _ r n S hS
  classical
  refine ⟨expandOnComplement p K S, ⟨fun v houtside => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeff_expandOnComplement S⟩
  · have hmem : v ∈ S := by
      by_contra h
      exact houtside ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_expandOnComplement, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, derivative_zero]
      rfl
    · by_contra hne
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hne
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (slotDegree_of_variable_derivative (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := pow_le_slotDegree_of_ne_zero p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [slotDegree_single_one, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hmem u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_expandOnComplement] at hβ
    rw [← weight_mapDomain]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      have hdiag : wittDerivative p K (Finsupp.single v.1 1) (X v.1) = 1 := by
        rw [wittDerivative_eq_coeff, expand_linear_coeff,
          carry_linear_coeff_zero (u := v.1) (v := v.1) (by intro h; exact lt_irrefl _ h.2)]
        simp
      rw [mapDomain_single, hdiag, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (WittCoordinatePolynomial K (constantDepth r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weight_add_of_slotDegree_add p (slotDegree_of_variable_derivative (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constantCoeff_wittDerivative, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : WittCoordIdx (constantDepth r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_expandOnComplement] at ha
    obtain ⟨b, hb, e⟩ := support_derivative ha
    rw [← weight_mapDomain, ← weight_add_of_slotDegree_add p e]
    exact hQ b hb

end RationalAbcReading.Elimination
