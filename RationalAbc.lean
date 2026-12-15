import RationalAbc.Membership
import RationalAbc.Cutoff
import RationalAbc.LogGap
import RationalAbc.PrimeSelection
import RationalAbc.LocalEstimate.Choice
import RationalAbc.LocalEstimate.ShiftCost
import RationalAbc.LocalEstimate.Division
import RationalAbc.LocalEstimate.Transfer
import RationalAbc.LocalEstimate.TranslatedSpan
import RationalAbc.LocalEstimate.Pairing
import RationalAbc.LocalEstimate.GridShifts
import RationalAbc.LocalEstimate.LiftLength
import RationalAbc.LocalEstimate.LowWeightProjection
import RationalAbc.Certificates
import RationalAbc.Elimination.Support
import RationalAbc.Elimination.IdealPowerDerivative
import RationalAbc.Elimination.PolynomialDependence
import RationalAbc.Elimination.SubspaceReduction
import RationalAbc.Elimination.BoxRemainder
import RationalAbc.Elimination.WeightedRemainder
import RationalAbc.Elimination.WeightedFiltration
import RationalAbc.Elimination.ProductWeights
import RationalAbc.Elimination.EliminateVariable
import RationalAbc.Elimination.IdealPowerReduction
import RationalAbc.Elimination.IdealPowerDescent
import RationalAbc.Elimination.IrreducibleFactor
import RationalAbc.Elimination.OneSlotGrid
import RationalAbc.Elimination.FrobeniusObstruction
import RationalAbc.Elimination.HomogeneousLiftLevelZero
import RationalAbc.Elimination.SingleCoordinateWitt
import RationalAbc.Elimination.ClosedSupportDerivative
import RationalAbc.Elimination.WeightedSimplexCount
import RationalAbc.Elimination.SlotSlice
import RationalAbc.Elimination.WittCharacterCoefficients
import RationalAbc.Elimination.OneSlotCriterion
import RationalAbc.Elimination.TranslatedDerivative
import RationalAbc.Elimination.DerivativePowerSlotSpan
import RationalAbc.Elimination.DerivativeBaseChange
import RationalAbc.Elimination.FirstDerivativeOriginal
import RationalAbc.Elimination.GridSubstitution
import RationalAbc.Elimination.UnivariateCoordinate
import RationalAbc.Elimination.SaturatedIterateDeterminant
import RationalAbc.Elimination.ComplementTranslation
import RationalAbc.Elimination.ClosedSupportPower
import RationalAbc.Elimination.WittRepresentationConvolution
import RationalAbc.LocalAssembly
import RationalAbc.RuleSizes
import RationalAbc.UniformTransfer

/-!
# Rational abc and the logarithmic gap

Reading edition of project 11, P.M95433 lines 21–27 and P.M51623 lines 23–37.
The numerical cutoff is explicit. The first theorem isolates three
inputs. The second fixes the certificate predicate and reduces its
construction to elimination. The third restores the original vanishing
test and reduces the radical bound to second-stage membership.
The last theorem supplies both membership stages, leaving elimination
and uniform prime selection.

The same inequality for large c yields two results. In the first, j depends
only on the requested exponent. In the second, j depends on c itself.
-/

namespace RationalAbcReading

/-- Both estimates use exactly the same function of j. -/
theorem abc_and_logGap_of_prime_selection (V : PrimeVanishing) {cert : Certificate}
    (build : CertificateFromBalance cert)
    (deduce : LogBoundFromCertificate cert (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 := by
  have above := logRadicalAbove_of_prime_selection V build deduce
    (heightEnvelope explicitGrowth) uniform
  exact ⟨abc_of_threshold_family _ above cutoff_bound,
    logGap_of_threshold_family _ above cutoff_bound⟩

-- Project 11 · P.M51623 · lines 23–37 · adapted
-- Supply the construction from P.M58921 with the proved auxiliary polynomial.
-- The arithmetic implication and uniform prime selection are still hypotheses.
theorem abc_and_logGap_of_elimination (V : PrimeVanishing)
    (eliminate : Certificates.Elimination)
    (deduce : LogBoundFromCertificate Certificates.homogeneousCertificate (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_prime_selection V (Certificates.certificate_from_balance eliminate)
    deduce uniform

-- Project 11 · P.M51623 · lines 25–30 · adapted
-- Use the concrete vanishing test. The weighted point and the contradiction
-- at the selected prime reduce the radical bound to a membership statement.
theorem abc_and_logGap_of_second_stage
    (eliminate : Certificates.Elimination)
    (member : WeightedPoint.SecondStageMembership)
    (uniform : UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination WeightedPoint.terminalVanishing eliminate
    (WeightedPoint.radical_bound member) uniform

-- Project 11 · P.M51623 · lines 25–30 · adapted
-- Combine the two membership stages with the weighted-point argument.
-- Elimination and the uniform prime-selection bound remain explicit.
theorem abc_and_logGap_of_elimination_and_selection
    (eliminate : Certificates.Elimination)
    (uniform : UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination WeightedPoint.terminalVanishing eliminate
    Membership.radical_bound_from_certificate uniform

-- Project 11 · P.M51623 · lines 25–30 · adapted
-- Isolate first-stage membership. Weight transfer (P.M65465) and the
-- second-stage reduction (P.M34862) supply the rest of the membership input.
theorem abc_and_logGap_of_first_stage
    (eliminate : Certificates.Elimination)
    (first : Membership.FirstStageMembership)
    (uniform : UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_second_stage eliminate
    (Membership.second_stage_membership Membership.weight_transfer first) uniform

end RationalAbcReading
