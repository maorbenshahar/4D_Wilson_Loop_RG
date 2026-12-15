import CoreLean.WilsonLoop.Core.InfiniteVolumeIntegrand
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# Monomials in the distances to the singular points

Supplement `S-prop:bare-polarisation`, Step 2, and "Bloch norms": the bounds of the terms of a
one-loop integrand are products of powers `d(p' + kp)^{e_k}` of the distances to the singular
points `p' ≡ -kp`, `k ∈ K`, with negative exponents at the propagators and positive ones at the
differences `D₀`, whose symbols vanish at zero momentum.  The degree of such a term is the largest
of the singular exponents `-e_k`, not their sum, when the singular points are separated.  This
file gives these monomials, their products, and their bound by the sum
`Σ_{k ∈ K} d(p' + kp)^{-s}` of `S-lem:infinite-volume`, so that the degrees of a product of
factors are counted with `Asymptotics.IsBigO` by adding exponents.

## Main definitions

* `momentumMonomial K e`: the function `(p', p) ↦ ∏_{k ∈ K} d(p' + kp)^{e k}`.

## Main statements

* `momentumMonomial_mul_le`, `isBigO_momentumMonomial_mul`: the product of two monomials is at
  most the monomial of the sum of the exponents.
* `momentumMonomial_single`: a single power `d(p' + kp)^a`, `k ∈ K`, is a monomial.
* `isBigO_momentumMonomial_sum`: **a monomial whose singular exponents are at least `-s`, at
  separated singular points, is `O(Σ_{k ∈ K} d(p' + kp)^{-s})`** on the regular pairs.
* `isBigO_rpow_mul_rpow_rpow_add`: the same product rule for the powers of one function.
* `isBigO_fst_one`, `isBigO_snd_one`: on the regular pairs of the Brillouin zone with `p` in a
  compact set, the momenta are bounded.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-lem:infinite-volume`, "Bloch norms".
-/

open Asymptotics Filter Set
open scoped Real

namespace CoreLean.WilsonLoop

open IsInfiniteVolumeIntegrand (SingularPointsSeparated)

variable {ι : Type*} [Fintype ι] {K : Finset ℤ}

/-- **The monomial in the distances to the singular points** `p' ≡ -kp`, `k ∈ K`:
`(p', p) ↦ ∏_{k ∈ K} d(p' + kp)^{e k}`, with `d` the distance to `2π ℤ^ι` (`momentumDist`).
Negative exponents are singular factors (propagators), positive ones vanishing factors
(differences `D₀`). -/
noncomputable def momentumMonomial (K : Finset ℤ) (e : ℤ → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  ∏ k ∈ K, momentumDist (x.1 + k • x.2) ^ e k

theorem momentumMonomial_nonneg (e : ℤ → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    0 ≤ momentumMonomial K e x :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _

@[simp]
theorem momentumMonomial_zero (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    momentumMonomial K 0 x = 1 := by
  simp [momentumMonomial]

/-- **A single power is a monomial**: `d(p' + kp)^a` for `k ∈ K`. -/
theorem momentumMonomial_single {k : ℤ} (hk : k ∈ K) (a : ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    momentumMonomial K (Pi.single k a) x = momentumDist (x.1 + k • x.2) ^ a := by
  rw [momentumMonomial, Finset.prod_eq_single k (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hk h),
    Pi.single_eq_same]

/-- **The product of two monomials is at most the monomial of the sum of the exponents**, with
equality off the singular points (`Real.le_rpow_add`). -/
theorem momentumMonomial_mul_le (e e' : ℤ → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    momentumMonomial K e x * momentumMonomial K e' x ≤ momentumMonomial K (e + e') x := by
  rw [momentumMonomial, momentumMonomial, momentumMonomial, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)
    (Real.rpow_nonneg (momentumDist_nonneg _) _)) fun _ _ ↦ Real.le_rpow_add
      (momentumDist_nonneg _) _ _

/-- The product rule of the monomials as `IsBigO`, along every filter. -/
theorem isBigO_momentumMonomial_mul {α : Type*} (l : Filter α)
    (m : α → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (e e' : ℤ → ℝ) :
    (fun y ↦ momentumMonomial K e (m y) * momentumMonomial K e' (m y)) =O[l]
      fun y ↦ momentumMonomial K (e + e') (m y) :=
  IsBigO.of_bound 1 <| Eventually.of_forall fun y ↦ by
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (momentumMonomial_nonneg _ _)
      (momentumMonomial_nonneg _ _)), Real.norm_of_nonneg (momentumMonomial_nonneg _ _)]
    exact momentumMonomial_mul_le _ _ _

/-- **The product rule for the powers of one nonnegative function**, `u^a u^b = O(u^{a + b})`
(`Real.le_rpow_add`). -/
theorem isBigO_rpow_mul_rpow_rpow_add {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : ∀ y, 0 ≤ u y) (a b : ℝ) :
    (fun y ↦ u y ^ a * u y ^ b) =O[l] fun y ↦ u y ^ (a + b) :=
  IsBigO.of_bound 1 <| Eventually.of_forall fun y ↦ by
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hu y) _)
      (Real.rpow_nonneg (hu y) _)), Real.norm_of_nonneg (Real.rpow_nonneg (hu y) _)]
    exact Real.le_rpow_add (hu y) a b

/-- The singular points of a subset are separated if those of the set are. -/
theorem IsInfiniteVolumeIntegrand.SingularPointsSeparated.subset {J : Finset ℤ}
    {L : Set (EuclideanSpace ℝ ι)} (h : SingularPointsSeparated K L) (hJK : J ⊆ K) :
    SingularPointsSeparated J L :=
  fun p hp j hj k hk hjk ↦ h p hp j (hJK hj) k (hJK hk) hjk

/-- The monomial over `J` is `O(Σ_{k ∈ J} d(p' + kp)^{-s})` on the regular pairs of `J`, by
induction on `J`: each new singular factor is at a point separated from the previous ones
(`isBigO_rpow_neg_mul_rpow_neg_sum`). -/
private theorem isBigO_momentumMonomial_sum_self {J : Finset ℤ} (hJ : J.Nonempty)
    {L : Set (EuclideanSpace ℝ ι)} (hL : IsCompact L) (hsep : SingularPointsSeparated J L)
    {e : ℤ → ℝ} {s : ℝ} (he : ∀ k ∈ J, -s ≤ e k) :
    momentumMonomial J e =O[𝓟 (regularPairs J L)]
      fun x ↦ ∑ k ∈ J, momentumDist (x.1 + k • x.2) ^ (-s) := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton k =>
    have h := isBigO_rpow_neg_momentumDist_sum (K := {k}) (Finset.mem_singleton_self k)
      (a := -e k) (s := s) (by linarith [he k (Finset.mem_singleton_self k)]) L
    have hM : momentumMonomial (ι := ι) {k} e = fun x ↦ momentumDist (x.1 + k • x.2) ^ e k :=
      funext fun x ↦ by simp [momentumMonomial]
    simpa only [neg_neg, hM] using h
  | cons k J hk hJ ih =>
    have hk₀ : k ∈ Finset.cons k J hk := Finset.mem_cons_self k J
    have hkJ : ∀ i ∈ J, -s ≤ e i := fun i hi ↦ he i (Finset.mem_cons_of_mem hi)
    have hsub : regularPairs (Finset.cons k J hk) L ⊆ regularPairs J L :=
      regularPairs_mono (Finset.subset_cons hk) subset_rfl
    have ihJ := (ih (hsep.subset (Finset.subset_cons hk)) hkJ).mono (principal_mono.2 hsub)
    have hmul := (isBigO_refl (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      momentumDist (x.1 + k • x.2) ^ e k) (𝓟 (regularPairs (Finset.cons k J hk) L))).mul ihJ
    simp only [Finset.mul_sum] at hmul
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans
      (hmul.trans (IsBigO.fun_sum fun i hi ↦ ?_))
    · rw [one_mul, momentumMonomial, momentumMonomial, Finset.prod_cons]
    · have hi₀ : i ∈ Finset.cons k J hk := Finset.mem_cons_of_mem hi
      have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
      have h := isBigO_rpow_neg_mul_rpow_neg_sum hk₀ hi₀ (a := -e k) (b := s) (s := s)
        (by linarith [he k hk₀]) le_rfl hL fun p hp ↦ hsep p hp k hk₀ i hi₀ hki
      simpa only [neg_neg] using h

/-- **A monomial whose singular exponents are at least `-s`, at separated singular points, is
`O(Σ_{k ∈ K} d(p' + kp)^{-s})`** on the regular pairs with `p` in a compact set `L` (Supplement
`S-prop:bare-polarisation`, Step 2: the five terms of `I(ℓ, ξ)` are "of degree at most `3`"; and
`S-lem:infinite-volume`): if the exponents `e k`, `k ∈ J`, are at least `-s`, the singular
points of `J` are separated on `L`, and the exponents off `J` are nonnegative, the monomial has
degree at most `s`; near one singular point the other factors are bounded. -/
theorem isBigO_momentumMonomial_sum {J : Finset ℤ} (hJK : J ⊆ K) (hJ : J.Nonempty)
    {L : Set (EuclideanSpace ℝ ι)} (hL : IsCompact L) (hsep : SingularPointsSeparated J L)
    {e : ℤ → ℝ} {s : ℝ} (he : ∀ k ∈ J, -s ≤ e k) (he' : ∀ k ∈ K, k ∉ J → 0 ≤ e k) :
    momentumMonomial K e =O[𝓟 (regularPairs K L)]
      fun x ↦ ∑ k ∈ K, momentumDist (x.1 + k • x.2) ^ (-s) := by
  set D := π * √(Fintype.card ι : ℝ)
  have hJ' := (isBigO_momentumMonomial_sum_self hJ hL hsep he).mono
    (principal_mono.2 (regularPairs_mono hJK subset_rfl))
  -- the factors off `J` are bounded by `D ^ e k`
  have hrest : momentumMonomial (K \ J) e =O[𝓟 (regularPairs K L)] fun _ ↦ (1 : ℝ) :=
    IsBigO.of_bound (∏ k ∈ K \ J, D ^ e k) <| Eventually.of_forall fun x ↦ by
      rw [norm_one, mul_one, Real.norm_of_nonneg (momentumMonomial_nonneg _ _)]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _)
        fun k hk ↦ ?_
      rw [Finset.mem_sdiff] at hk
      exact Real.rpow_le_rpow (momentumDist_nonneg _) (momentumDist_le _) (he' k hk.1 hk.2)
  have hsum : (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ∑ k ∈ J, momentumDist (x.1 + k • x.2) ^ (-s)) =O[𝓟 (regularPairs K L)]
      fun x ↦ ∑ k ∈ K, momentumDist (x.1 + k • x.2) ^ (-s) :=
    IsBigO.of_bound 1 <| Eventually.of_forall fun x ↦ by
      have hnn (k : ℤ) : 0 ≤ momentumDist (x.1 + k • x.2) ^ (-s) :=
        Real.rpow_nonneg (momentumDist_nonneg _) _
      rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hnn k),
        Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hnn k)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hJK fun k _ _ ↦ hnn k
  have h := (hJ'.trans hsum).mul hrest
  simp only [mul_one] at h
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)) h
  rw [one_mul, momentumMonomial, momentumMonomial, momentumMonomial,
    ← Finset.prod_sdiff hJK, mul_comm]

/-! ### The momenta of the regular pairs -/

/-- On the pairs with `p'` in the Brillouin zone, `p'` is bounded. -/
theorem isBigO_fst_one {S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hS : S ⊆ Prod.fst ⁻¹' EuclideanSpace.cube ι π) :
    (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =O[𝓟 S]
      fun _ ↦ (1 : ℝ) :=
  continuous_id.isBigO_one_of_mapsTo (g := Prod.fst) EuclideanSpace.isCompact_cube fun _ hx ↦ hS hx

/-- On the pairs with `p` in a compact set `L`, `p` is bounded. -/
theorem isBigO_snd_one {S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {L : Set (EuclideanSpace ℝ ι)} (hL : IsCompact L) (hS : S ⊆ Prod.snd ⁻¹' L) :
    (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =O[𝓟 S]
      fun _ ↦ (1 : ℝ) :=
  continuous_id.isBigO_one_of_mapsTo (g := Prod.snd) hL fun _ hx ↦ hS hx

end CoreLean.WilsonLoop
