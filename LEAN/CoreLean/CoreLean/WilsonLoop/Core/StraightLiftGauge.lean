module

public import CoreLean.SFCovariance
public import CoreLean.SFGaugeTransfer
public import CoreLean.WilsonLoop.Core.BlockMeanTransports
public import CoreLean.WilsonLoop.Core.AverageDomain
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.ChangeOfBase
public import CoreLean.WilsonLoop.ForMathlib.Algebra.GroupWithZero.Units.Basic
public import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds

/-!
# Gauge covariance of the corrected straight lift

The corrected straight lift `𝓛 = 𝒯 - 1_F 𝒯 N⁻¹ χ_D (Q₁ 𝒯 - 1)` of Supplement `lem:form-lift` is
built from the straight transpose, the linear averages, the mask of the crossing bonds and the
inverse face blocks. Each of them is covariant under a unitary change of gauge, where the relative
averages are in their charts; so the lift and its transpose are covariant. With the locality of the
transposed lift in the gauge field this brings the transposed lift at a coarse bond into a local
gauge in which the gauge field is near `1`, where its bounds are known.

## Main statements

* `stepTranspose_AdF1`: the transposes of two intertwined maps are intertwined.
* `faceInv_gauge`, `straightLift_gauge`, `straightLiftT_gauge`: covariance of the inverse face
  blocks, the lift and its transpose.
* `straightLiftT_apply_eq_Ad_inv`: the transposed lift at a coarse bond is the transposed lift, in
  a local gauge, at any gauge field which is near `1` everywhere and agrees with the gauge
  transform around the first end.
* `exists_norm_straightLiftT_apply_le_of_gauge`: the transposed lift at a coarse bond is bounded
  by the supremum of its argument near the bond, if the gauge field is near `1` around the first
  end in some unitary gauge.

## Implementation notes

The covariance of the linear averages (`Qlin_gauge`) holds where the relative averages are in their
charts (`GoodAt`, `LoopsGood`). For the local statements the gauge field in the local gauge is
continued by `1` (`Config.restrictOn`); the continued field has small plaquettes on the whole torus,
so that the charts hold at every bond.

## References

Supplement `lem:form-lift`(ii), (iv), `lem:change-of-base`(iii) (the operators in the local gauge),
`lem:regular-averages`(i) (the transpose of the lift). Core `lem:covariance`,
`prop:relative-average`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean.MultiscaleAverages

open RelativeAverage LatticePaths ConcretePairing Blocks BlockHolonomies
open WilsonLoop (bondsIn siteBox EqOnBondsIn)

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "Lc" => ((2 * h + 1 : ℕ) : ℂ)

/-! ### Conjugation of forms -/

theorem AdF1_sub {n : ℕ} (u : Site n → GLN) (A B : Form1 N n) :
    AdF1 u (A - B) = AdF1 u A - AdF1 u B := by
  funext μ x
  exact Ad_sub _ _ _

theorem AdF1_AdF1_inv {n : ℕ} (u : Site n → GLN) (A : Form1 N n) :
    AdF1 u⁻¹ (AdF1 u A) = A := by
  funext μ x
  simp only [AdF1, Pi.inv_apply, ← Ad_mul, inv_mul_cancel, Ad_one]

/-- The cut-off to the bonds of a set of sites commutes with the conjugation of forms. -/
theorem restrictOn_AdF1 {n : ℕ} [NeZero n] (D : Site n → Prop) (u : Site n → GLN) (Z : Form1 N n) :
    Form1.restrictOn D (AdF1 u Z) = AdF1 u (Form1.restrictOn D Z) := by
  funext ν z
  by_cases hz : (ν, z) ∈ Form1.bondsIn D
  · simp only [Form1.restrictOn_apply_of_mem _ hz, AdF1]
  · simp [Form1.restrictOn_apply_of_notMem _ hz, AdF1, Ad]

/-! ### Transposes of intertwined maps -/

/-- **Transposes of intertwined maps**: if `T' Ad_u = Ad_{u'} T`, then `T'ᵀ Ad_{u'} = Ad_u Tᵀ`. The
pairings are invariant under every conjugation, unitary or not. -/
theorem stepTranspose_AdF1 {n n' : ℕ} [NeZero n] [NeZero n'] (r : ℂ)
    {T T' : Form1 N n →ₗ[ℂ] Form1 N n'} {u : Site n → GLN} {u' : Site n' → GLN}
    (hT : ∀ B, T' (AdF1 u B) = AdF1 u' (T B)) (Z : Form1 N n') :
    stepTranspose r T' (AdF1 u' Z) = AdF1 u (stepTranspose r T Z) := by
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate one_pos).1
  intro B
  obtain ⟨A, rfl⟩ : ∃ A, AdF1 u A = B := by
    refine ⟨AdF1 u⁻¹ B, ?_⟩
    simpa using AdF1_AdF1_inv u⁻¹ B
  rw [map_sub, LinearMap.sub_apply, pairForm1_stepTranspose, hT, SFBounds.pairForm1_AdF1,
    SFBounds.pairForm1_AdF1, pairForm1_stepTranspose, sub_self]

/-! ### The pieces of the lift -/

/-- The mask `1_F` of the crossing bonds commutes with the conjugation of forms. -/
theorem crossMask_AdF1 (hj : j < k) (u : Site Fine → GLN) (B : Form1 N Fine) :
    crossMask hj (AdF1 u B) = AdF1 u (crossMask hj B) := by
  funext ν z
  by_cases hz : CrossesBlock hj ν z
  · simp only [crossMask_apply, Form1.cutOff_apply_of_mem hz, AdF1]
  · simp [crossMask_apply, Form1.cutOff_apply_of_notMem hz, AdF1, Ad]

/-- `Ad_g` as a unit of the continuous linear maps of the matrices. -/
private def adUnit (g : GLN) : (Mat →L[ℂ] Mat)ˣ where
  val := AdL g
  inv := AdL g⁻¹
  val_inv := ContinuousLinearMap.ext fun X ↦ by
    simp only [mul_apply_eq_comp, AdL_apply, ← Ad_mul, mul_inv_cancel, Ad_one,
      one_apply_eq_self]
  inv_val := ContinuousLinearMap.ext fun X ↦ by
    simp only [mul_apply_eq_comp, AdL_apply, ← Ad_mul, inv_mul_cancel, Ad_one,
      one_apply_eq_self]

variable (V : Config N (nn h m k j)) (u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ)

section Face

variable (μ : Fin 4) (y : Site (nn h m k (j + 1))) (hj : j < k) (hn : 4 * h + 4 ≤ nn h m k j)
  (hu : ∀ z, IsU (u z)) (hg : GoodAt V (up h m k j y) h)
  (hg' : GoodAt V (cPlus (up h m k j y) μ h) h) (hl : LoopsGood V (up h m k j y) μ h)

include hn hu hg hg' hl in
/-- **The inverse face block is covariant** (Supplement `lem:form-lift`(i)): a unitary change of
gauge conjugates `N_c⁻¹` by the gauge transformation at the initial site. -/
theorem faceInv_gauge (W : Mat) :
    faceInv (V.gauge u) μ y hj (Ad (u (up h m k j y)) W) =
      Ad (u (up h m k j y)) (faceInv V μ y hj W) := by
  set p := adUnit (u (up h m k j y))
  have hF : Lc • faceN (V.gauge u) μ y hj =
      (p : Mat →L[ℂ] Mat) * (Lc • faceN V μ y hj) * ((p⁻¹ : (Mat →L[ℂ] Mat)ˣ) : Mat →L[ℂ] Mat) := by
    refine ContinuousLinearMap.ext fun X ↦ ?_
    have hX : X = Ad (u (up h m k j y)) (Ad (u (up h m k j y))⁻¹ X) := by
      rw [← Ad_mul, mul_inv_cancel, Ad_one]
    conv_lhs => rw [hX]
    simp only [smul_apply, mul_apply_eq_comp,
      faceN_gauge V u μ y hj hn hu hg hg' hl, Ad_smul, p, adUnit, Units.val_mk, Units.inv_mk,
      AdL_apply]
  rw [faceInv, faceInv, hF, Ring.inverse_units_conj]
  simp only [smul_apply, mul_apply_eq_comp, p, adUnit,
    Units.val_mk, Units.inv_mk, AdL_apply, ← Ad_mul, inv_mul_cancel, Ad_one, Ad_smul]

end Face

variable {V u}

section Global

variable (hj : j < k) (hn : 4 * h + 4 ≤ nn h m k j) (hu : ∀ z, IsU (u z))
  (hg : ∀ y : Site (nn h m k (j + 1)), GoodAt V (up h m k j y) h)
  (hl : ∀ (y : Site (nn h m k (j + 1))) κ, LoopsGood V (up h m k j y) κ h)

include hn hu hg hl

/-- The inverse face blocks of all coarse bonds are covariant. -/
theorem faceInvForm_gauge (Z : Form1 N Coarse) :
    faceInvForm (V.gauge u) hj (AdF1 (u ∘ up h m k j) Z) =
      AdF1 (u ∘ up h m k j) (faceInvForm V hj Z) := by
  funext μ y
  have hg' : GoodAt V (cPlus (up h m k j y) μ h) h := by
    rw [cPlus, SFCov.ofs_up_single h m k j hj y μ]
    exact hg _
  exact faceInv_gauge V u μ y hj hn hu (hg y) hg' (hl y μ) (Z μ y)

/-- **The corrected lift is covariant** (Supplement `lem:form-lift`(ii), (iv)):
`𝓛(V^u) Ad_{u ∘ L} = Ad_u 𝓛(V)` for a unitary gauge transformation `u`, where the relative
averages of `V` are in their charts. -/
theorem straightLift_gauge (D : Site Coarse → Prop) (X : Form1 N Coarse) :
    straightLift (V.gauge u) hj D (AdF1 (u ∘ up h m k j) X) =
      AdF1 u (straightLift V hj D X) := by
  have hT := straightStepT_gauge V u
  have hQ (B : Form1 N Fine) := SFCov.Qstep_gauge h m k j hj V u B
    (fun z X ↦ by rw [SupportCont.opNorm_Ad_unitary (hu z)]; linarith [norm_nonneg X]) hg hl
  change straightStepT (V.gauge u) (AdF1 (u ∘ up h m k j) X) -
      crossMask hj (straightStepT (V.gauge u) (faceInvForm (V.gauge u) hj (Form1.restrictOn D
        (Qstep h m k j (V.gauge u) (straightStepT (V.gauge u) (AdF1 (u ∘ up h m k j) X)) -
          AdF1 (u ∘ up h m k j) X)))) = _
  rw [hT, hQ, ← AdF1_sub, restrictOn_AdF1, faceInvForm_gauge hj hn hu hg hl, hT, crossMask_AdF1,
    ← AdF1_sub]
  rfl

/-- **The transposed lift is covariant** (Supplement `lem:form-lift`(ii), (iv)):
`𝓛(V^u)ᵀ Ad_u = Ad_{u ∘ L} 𝓛(V)ᵀ`. -/
theorem straightLiftT_gauge (D : Site Coarse → Prop) (g : Form1 N Fine) :
    straightLiftT (V.gauge u) hj D (AdF1 u g) = AdF1 (u ∘ up h m k j) (straightLiftT V hj D g) :=
  stepTranspose_AdF1 _ (straightLift_gauge hj hn hu hg hl D) g

end Global

/-! ### The transposed lift in a local gauge -/

section Local

variable [NeZero N] (hj : j < k) (hn : 4 * h + 4 ≤ nn h m k j)

include hn in
/-- **The transposed lift at a coarse bond in a local gauge** (Supplement `lem:change-of-base`(iii),
`lem:regular-averages`(i)): if a gauge field `W`, unitary and within `a` of `1` on every bond with
`2^{14} √N L² a ≤ 1`, agrees with `V^u` on the bonds within `5L` of the first end `Ly`, then
`(𝓛(V)ᵀg)(y) = Ad_{u(Ly)}⁻¹ (𝓛(W)ᵀ Ad_u g)(y)`. -/
theorem straightLiftT_apply_eq_Ad_inv {V W : Config N (nn h m k j)} (y : Site (nn h m k (j + 1)))
    {u : Site (nn h m k j) → GLN} (hu : ∀ z, IsU (u z)) {a : ℝ}
    (ha' : 2 ^ 14 * Real.sqrt N * (2 * h + 1) ^ 2 * a ≤ 1)
    (hW : ∀ ν z, IsU (W ν z) ∧ ‖(W ν z : Mat) - 1‖ ≤ a)
    (hWV : EqOnBondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))) W (V.gauge u))
    (g : Form1 N (nn h m k j)) (μ : Fin 4) :
    straightLiftT V hj ⊤ g μ y = Ad (u (up h m k j y))⁻¹
      (straightLiftT W hj ⊤ (AdF1 u g) μ y) := by
  have hP : PlaqBoundHS W Set.univ (4 * a) :=
    plaqBoundHS_of_norm_sub_one_le fun μ x _ _ ↦ hW μ x
  have hWg : W.IsGaugeField := fun ν z ↦ (hW ν z).1
  have ha : 0 ≤ a := (norm_nonneg _).trans (hW 0 0).2
  have hg (y' : Site (nn h m k (j + 1))) : GoodAt W (up h m k j y') h :=
    goodAt_of_plaqBoundHS hWg (hP.mono (Set.subset_univ _) le_rfl) (by nlinarith)
  have hl (y' : Site (nn h m k (j + 1))) (κ : Fin 4) : LoopsGood W (up h m k j y') κ h :=
    loopsGood_of_plaqBoundHS hWg (hP.mono (Set.subset_univ _) le_rfl) (by nlinarith)
  have hcov := congrFun (congrFun
    (straightLiftT_gauge (u := u⁻¹) hj hn (fun z ↦ (hu z).inv) hg hl ⊤ (AdF1 u g)) μ) y
  rw [AdF1_AdF1_inv] at hcov
  refine Eq.trans ?_ hcov
  refine straightLiftT_congr_config hj hn y (fun b hb ↦ ?_) μ
  rw [← Config.gauge_gauge_inv V u]
  exact (EqOnBondsIn.gauge hWV (fun _ _ ↦ rfl) b hb).symm

/-- **The transposed lift near a gauge field which is near `1` in a local gauge** (Supplement
`lem:change-of-base`(iii), the operators; `lem:regular-averages`(i), the transpose of the lift):
its value at a coarse bond is at most `K` times the supremum of the form within `9h + 3` of the
first end, if in some unitary gauge the gauge field is within `a ≤ c` of `1` on the bonds within
`5L` of the first end. -/
theorem exists_norm_straightLiftT_apply_le_of_gauge (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} (y : Site (nn h m k (j + 1)))
        {u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ z, IsU (u z)) →
      ∀ {a : ℝ}, 0 ≤ a → a ≤ c →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        IsU (V.gauge u b.1 b.2) ∧ ‖(V.gauge u b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) →
      ∀ {g : Form1 N (nn h m k j)} {M : ℝ}, 0 ≤ M →
      (∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → ‖g κ x‖ ≤ M) →
      ∀ μ, ‖straightLiftT V hj ⊤ g μ y‖ ≤ K * M := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_le_on_box N h
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨min c (1 / (2 ^ 14 * Real.sqrt N * (2 * h + 1) ^ 2)), K, by positivity, hK, ?_⟩
  intro m k j hj hn V y u hu a ha hac hV g M hM hg μ
  have ha' : 2 ^ 14 * Real.sqrt N * (2 * h + 1) ^ 2 * a ≤ 1 := by
    have := hac.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set S := siteBox (up h m k j y) (5 * (2 * h + 1))
  have hW (ν : Fin 4) (z : Site (nn h m k j)) :
      IsU ((V.gauge u).restrictOn S ν z) ∧
        ‖((V.gauge u).restrictOn S ν z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a := by
    by_cases hb : (ν, z) ∈ bondsIn S
    · rw [(V.gauge u).eqOnBondsIn_restrictOn S (ν, z) hb]
      exact hV _ hb
    · simp only [Config.restrictOn, hb, ite_false, Units.val_one, sub_self, norm_zero]
      exact ⟨IsU.one, ha⟩
  rw [straightLiftT_apply_eq_Ad_inv hj hn y hu ha' hW ((V.gauge u).eqOnBondsIn_restrictOn S),
    SupportCont.opNorm_Ad_unitary (hu _).inv]
  refine (H (W' := (V.gauge u).restrictOn S) hj hn y ha (hac.trans (min_le_left _ _)) le_rfl
    (fun b _ ↦ ⟨(hW _ _).1, (hW _ _).1, (hW _ _).2, (hW _ _).2, by simp⟩) hM
    (fun κ x hx ↦ ?_) μ).1
  · change ‖Ad (u x) (g κ x)‖ ≤ M
    rw [SupportCont.opNorm_Ad_unitary (hu x)]
    exact hg κ x hx

end Local

end CoreLean.MultiscaleAverages
