import RationalAbc.Elimination.ComplementTranslation
import RationalAbc.Elimination.WeightedSimplexCount
import RationalAbc.LocalEstimate.Annihilators

/-!
# A supported power of the derivative ideal

Project 11, P.M71548. Original mathematics: Alpöge–Anonymous–Claude.

Let S be a downward-closed set of Witt coordinates, and suppose the
derivative ideal of Q of budget c contains a nonzero polynomial supported
on S. Rescale every index weight by p^m so that coordinate weights become
the natural numbers p^j. Translating the coordinates outside S turns the
low-weight derivatives of Q into elimination data whose box exponents are
(γ + 1) p^(m - j). Weighted elimination of an ideal power then gives a
nonzero polynomial R supported on S in a power ρ of the derivative ideal
of budget c + δ.

The exponent ρ counts the outer monomials of rescaled weight at most
δ p^m. The weighted simplex lower bound compares this count with the
product of the box exponents. This turns the weight bound γ ∏ a_v for R
into γ k! e^k ρ, where k is the number of coordinates outside S.

The input to the elimination step, P.M78287, remains a hypothesis.
The mapDomain weight identity in lines 18–23 repeats P.M36572, lines
26–29, so the proof reuses `weight_mapDomain` from the complement translation.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 12–13
def HasSupportedNonzero {K : Type} [Field K] {r n : ℕ}
    (J : Ideal (WittCoordinatePolynomial K (constantDepth r n)))
    (S : Set (WittCoordIdx (constantDepth r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

-- Project 11 · P.M90124 · lines 52–60
structure EliminationData {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ) : Prop where
  shift : ComplementShift w f τ
  fg : U.FG
  weightBound : ∀ Q ∈ U, NaturalWeightBound w Q γ
  lt : γ < g
  box : ∀ v, a v * w (f v) = g
  exists_nonzero_supported : ∃ R ∈ Ideal.span (U : Set (MvPolynomial σ K)), R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ

-- Project 11 · P.M90124 · lines 70–76
def WeightedIdealPowerElimination : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g δ : ℕ) (J : Ideal (MvPolynomial σ K)), EliminationData w f τ U a γ g → δ < g →
    (∀ Q ∈ U, ∀ β, weight (w ∘ f) β ≤ δ → (τ Q).coeff β ∈ J) →
    ∃ R, R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ ∧ R ∈ J ^ {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard ∧
      NaturalWeightBound w R (γ * ∏ v, a v)

-- Project 11 · P.M00775 · lines 28–32
def BoundedSupportedIdealPower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ)
    (S : Set (WittCoordIdx (constantDepth r (m + 1))))
    (Q : WittCoordinatePolynomial K (constantDepth r (m + 1))) (c : ℝ) (γ δ e : ℕ),
    ClosedCoordinateSupport S → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    HasSupportedNonzero (derivativeIdeal p c Q) S →
    ∃ (ρ : ℕ) (R : WittCoordinatePolynomial K (constantDepth r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ derivativeIdeal p (c + δ) Q ^ ρ ∧
      R ∈ weightAtMost p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

-- Project 11 · P.M00775 · line 85
def PowerBoundForClosedSupport : Prop :=
  WeightedIdealPowerElimination → TranslationOnComplement → BoundedSupportedIdealPower

-- Project 11 · P.M71548 · lines 11–16
private theorem natCast_weight {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

-- Project 11 · P.M71548 · lines 25–38
-- With coordinate weight p^j at level j, every index weight is scaled by p^m.
private theorem natural_weight_eq_scaled {p : ℕ} [Fact p.Prime] {r m : ℕ}
    (a : WittMultiIndex (constantDepth r (m + 1))) :
    ((weight (fun v : WittCoordIdx (constantDepth r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) =
      (p : ℝ) ^ m * indexWeight p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, indexWeight_add, mul_add]
  | single v k =>
    have hLevel : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, unitWeight_single, coordWeight, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at hLevel ⊢
    rw [← Nat.add_sub_cancel' hLevel, pow_add]
    field_simp

-- Project 11 · P.M71548 · lines 40–148 · adapted
theorem power_bound_for_closed_support : PowerBoundForClosedSupport := by
  intro hElimination hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ hUpper he hNonzero
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpPowPos : 0 < p ^ m := pow_pos hp0 m
  have hpCastPowPos : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpPowPos
  set w : WittCoordIdx (constantDepth r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ WittCoordIdx (constantDepth r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  -- U is spanned by the derivatives of Q of weight at most c.
  set U : Submodule K (WittCoordinatePolynomial K (constantDepth r (m + 1))) :=
    Submodule.span K ((fun I => wittDerivative p K I Q) ''
      {I : WittMultiIndex (constantDepth r (m + 1)) | indexWeight p 1 I ≤ c})
  have hUIdeal : ∀ Q' ∈ U, Q' ∈ derivativeIdeal p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (derivativeIdeal p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact derivative_mem hI Q) hQ'
  have hUWeight : ∀ Q' ∈ U, Q' ∈ weightAtMost p (constantDepth r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := weightAtMost p (constantDepth r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : indexWeight p 1 a ≤ γ - indexWeight p 1 I :=
        mem_weightAtMost_iff.1 (derivative_weightAtMost I hQ) a ha
      show indexWeight p 1 a ≤ γ
      linarith [unitWeight_nonneg (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hData : EliminationData w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((finite_bounded_indices (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_,
      fun v => ?_, ?_⟩
    · have h1 : indexWeight p 1 a ≤ γ := mem_weightAtMost_iff.1 (hUWeight Q' hQ') a ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [natural_weight_eq_scaled, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 hpCastPowPos.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) hpPowPos
    · have hLevel : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hLevel]
    · obtain ⟨R, hR, hRne, hRS⟩ := hNonzero
      refine ⟨R, ?_, hRne, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hUpper) hpPowPos
  -- Low-weight translated coefficients are derivatives of total budget at most c + δ.
  have hLowCoeff : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m →
      (τ Q').coeff β ∈ derivativeIdeal p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine derivativeIdeal_mono ?_ Q (derivative_mem_derivativeIdeal (hUIdeal Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (weight_mapDomain _ w β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, natural_weight_eq_scaled, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 hpCastPowPos]
  obtain ⟨R, hRne, hRS, hRPow, hRWeight⟩ :=
    hElimination (WittCoordIdx (constantDepth r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m)
      (derivativeIdeal p (c + δ) Q) hData hlt hLowCoeff
  -- Compare ρ = #A with the product of the box exponents.
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have hwrPos : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with hTDef
  have hT : 0 < T := by
    rw [hTDef]
    exact_mod_cast Nat.mul_pos hδ hpPowPos
  have hAReal : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, hTDef, hwr, ← natCast_weight, Nat.cast_le]
  have hfin : A.Finite := hAReal ▸ finite_weight_sublevel hwrPos T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ =>
    hAReal ▸ (le_of_lt hβ : weight wr β ≤ T)
  have hVolume := weighted_simplex_lower_bound hwrPos hT
  have hCount : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => hwrPos v
  have hBoxProduct : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hData.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have hScaled : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [hTDef]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at hVolume
    exact hVolume.trans (mul_le_mul_of_nonneg_right hCount (by positivity))
  have hBoxLe : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hBoxProduct]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) hScaled k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, hRne, by rwa [hrange] at hRS, hRPow, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast hRWeight a ha
  rw [natural_weight_eq_scaled, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show indexWeight p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ hpCastPowPos
  calc (p : ℝ) ^ m * indexWeight p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) := mul_le_mul_of_nonneg_left hBoxLe (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end RationalAbcReading.Elimination
