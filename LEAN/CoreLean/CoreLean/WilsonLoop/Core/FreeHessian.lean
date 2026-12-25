module

public import CoreLean.RetainedLandauOperatorsFinal
public import CoreLean.WilsonLoop.Core.FreeDataHessian
public import CoreLean.WilsonLoop.Core.FreeHessianComparison
public import CoreLean.WilsonLoop.Core.MinimiserRegime

/-!
# The second derivative on the fields of the box

## Main definitions

* `CubeTestParams.freeConfig` is `U^e = U_{n,Z}(V^e)`, continued by one to the torus.
* `CubeTestParams.freeHessian` is `𝖰(δ)`: the bracket of Core `eq:data-expansion` at the pair
  `(U^e, J(U^e))`, on the inner domain of `Z`.
* `FreeHessianNumbers`, `MinimiserConstants.IsFreeHessianNumbers`: the numbers of
  `lem:free-hessian`, and that its conclusion holds with them.

## Main statements

* `DomainSeq.norm_dataActionBracket_sub_le` compares the brackets at `U^e` and at the pure gauge.
* `MinimiserConstants.IsMinimalOrbit.exists_free_hessian` is Core `lem:free-hessian`:
  `Re 𝖰(δ) ≥ (8 ℓ⁴)⁻¹ ‖δ‖₂²` for `ℓ = 100 M`, at numbers of `thm:minimiser` above given numbers
  of `thm:landau-operators` and `thm:support`.
* `MinimiserConstants.eventually_exists_isFreeHessianNumbers`: so the numbers of the lemma exist
  for the numbers of `thm:minimiser` beyond some thresholds.

## Implementation notes

The three steps of the proof in the Core are `exists_free_hessian_base` (the base),
`exists_freeHessianComparison` (the comparison) and `free_hessian_pure_gauge_inner` (the pure
gauge). The bracket is evaluated at `J(U^e)` itself, the current of the continued configuration.
The comparison uses the current continued by zero from the bonds whose six plaquettes are in `Z`.
Near the inner domain these are all the bonds (`six_of_mem_nearD_retainedSupportInner`), and the
operators do not read the pair elsewhere (`IsFreeHessianBase.freeHessianPairing_one`).

## References

Core, `lem:free-hessian`, `eq:free-hessian-smallness`, `eq:data-expansion`, `prop:free-data`,
`eq:layer-condition`, `thm:minimiser`, `thm:support`, `thm:landau-operators`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices LatticePaths SequenceIndex WalkLocal RetainedVariational
  RelativeAverage GaugeGroup SFBounds PairConcrete RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The comparison of the brackets** (Core `lem:free-hessian`). On a disc of analyticity on
which the inverse pairing is at most `K d`, the second inequality of
`eq:free-hessian-smallness` makes the bracket at the pair `(U^e, J(U^e))` differ from the
bracket at the pure gauge by at most `(8 ℓ⁴)⁻¹ d`. -/
theorem DomainSeq.norm_dataActionBracket_sub_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) {hG : G.LieInput}
    {W : Set (Site (SequenceAverages.N0 D.toSeqDom))}
    {Ue : SupportedConfig D.toSeqDom W N} {α : ℝ}
    {w : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Form1 N (SequenceAverages.N0 D.toSeqDom)} (h : IsFreeHessianBase G D.toSeqDom W Ue α w A)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hΩ : D.toSeqDom.IsWide ΩD) (hm : 2 ≤ e)
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : ∀ x ∈ nearD D.toSeqDom (D.toSeqDom.ef ⁻¹' ΩD), ∀ i, SupportCont.Six (PlaqIn W) i x)
    {j : ℕ} {δ : Fin 4 × Site (S.cellNum j) → LieSpace hG} {σ a₂ K d ℓ : ℝ}
    (hf : IsFreeHessianDisc (freeHessianPairing (S := D.toSeqDom) hG ΩD (oneC.gauge w) A
      (freeHessianCurrent (S := D.toSeqDom) hG Ue) (D.layerConstraint hG j δ))
      σ a₂ (K * d)) (ha : 0 < a₂) (hσ : 0 ≤ σ) (hK : 1 ≤ 16 * K * ℓ ^ 4) (hd : 0 ≤ d)
    (hsmall : 16 * K * σ * ℓ ^ 4 ≤ a₂) :
    ‖D.dataActionBracket hG ΩD (supportedConfigValue D.toSeqDom W Ue)
        (current (aC D.toSeqDom) hG (supportedConfigValue D.toSeqDom W Ue)) j δ -
      D.dataActionBracket hG ΩD (oneC.gauge w) 0 j δ‖ ≤ (8 * ℓ ^ 4)⁻¹ * d := by
  refine (congrArg norm ?_).trans_le (hf.sub_le_of_small ha hσ hK hd hsmall)
  exact (dataActionForm_sub_dataActionForm (S := D.toSeqDom) hG ΩD _ _ _ _ _).trans
    (congrArg₂ (· - ·) (h.freeHessianPairing_one hΩ hm (by exact_mod_cast hRM) hW _).symm
      (freeHessianPairing_zero (S := D.toSeqDom) _ _ _ _ _ _).symm)

namespace CubeTestParams

variable {C : CubeSystem} [CompactSpace G.carrier]

/-- **The base `U^e = U_{n,Z}(V^e)`** of Core `lem:free-hessian` as a configuration on the torus
of the minimal sequence of `Z`, continued by one outside the bonds of `Z`. -/
def freeConfig (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k)
    (Z : Finset (Site C.size)) (V : GField G (C.cellNum n)) :
    Config N (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom) :=
  supportedConfigValue _ _ (P.freeSupported 𝔱 n hn Z V)

section FreeConfig

variable {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z : Finset (Site C.size)} {V : GField G (C.cellNum n)}

omit [NeZero N] in
/-- On the bonds of `Z` the base is `U_{n,Z}(V)` (Core `lem:free-hessian`). -/
theorem freeConfig_of_mem {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn Z) :
    P.freeConfig 𝔱 n hn Z V b.1 (b.2.cast (P.freeSeq n hn Z).size_eq_N0) =
      (P.freeMinimiser 𝔱 n hn Z V ⟨b, hb⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  rw [freeConfig, freeSupported, SupportField.supportedConfigValue_toSupported,
    Config.cast_apply_cast, GField.toConfig_apply, SupportField.extend_of_mem 1 _ hb]

omit [NeZero N] in
/-- Off the bonds of `Z` the base is one (Core `lem:free-hessian`). -/
theorem freeConfig_of_notMem {b : Fin 4 × Site C.size} (hb : b ∉ bondsIn Z) :
    P.freeConfig 𝔱 n hn Z V b.1 (b.2.cast (P.freeSeq n hn Z).size_eq_N0) = 1 := by
  rw [freeConfig, freeSupported, SupportField.supportedConfigValue_toSupported,
    Config.cast_apply_cast, GField.toConfig_apply, SupportField.extend_of_notMem 1 _ hb]
  rfl

end FreeConfig

/-- **The bracket `𝖰(δ)`** of Core `lem:free-hessian`: the bracket of `eq:data-expansion` for the
minimal sequence of `Z` of the order `n`, the base `U^e = U_{n,Z}(V)` with its current `J(U^e)`
and the layer `j = n`. The Dirichlet domain is the inner domain of `Z` (`def:support`) at the
block size `L^m` with the setback `R₁`. The expansion `lem:data-action`(iii) of the action has to
be used with the same `m` and `R₁`: its bracket is that of the inner domain `W°` of the support. -/
def freeHessian (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k)
    (Z : Finset (Site C.size)) (m R₁ : ℕ) (V : GField G (C.cellNum n))
    (δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG) : ℂ :=
  (P.freeSeq n hn Z).dataActionBracket P.hG
    (retainedSupportInner (P.freeSeq n hn Z).toSeqDom m R₁ (C.toScales.toTorus Z))
    (P.freeConfig 𝔱 n hn Z V)
    (current (aC (P.freeSeq n hn Z).toSeqDom) P.hG (P.freeConfig 𝔱 n hn Z V)) n δ

/-- `𝖰(δ)` is the bracket of `eq:data-expansion` at `(U^e, J(U^e))` (Core `lem:free-hessian`). -/
theorem freeHessian_eq_dataActionBracket (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales)
    (n : ℕ) (hn : n ≤ C.k) (Z : Finset (Site C.size)) (m R₁ : ℕ) (V : GField G (C.cellNum n))
    (δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG) :
    P.freeHessian 𝔱 n hn Z m R₁ V δ = (P.freeSeq n hn Z).dataActionBracket P.hG
      (retainedSupportInner (P.freeSeq n hn Z).toSeqDom m R₁ (C.toScales.toTorus Z))
      (P.freeConfig 𝔱 n hn Z V)
      (current (aC (P.freeSeq n hn Z).toSeqDom) P.hG (P.freeConfig 𝔱 n hn Z V)) n δ :=
  rfl

end CubeTestParams

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- The numbers of Core `lem:free-hessian`: `C_d`, `ε_⋆` and `B₆` of its base, `a₂`, `δ₁` and `B₁`
of the comparison. -/
structure FreeHessianNumbers where
  Cd : ℝ
  εs : ℝ
  B₆ : ℝ
  a₂ : ℝ
  δ₁ : ℝ
  B₁ : ℝ
  one_le_Cd : 1 ≤ Cd
  εs_pos : 0 < εs
  B₆_nonneg : 0 ≤ B₆
  a₂_pos : 0 < a₂
  δ₁_pos : 0 < δ₁
  one_le_B₁ : 1 ≤ B₁

instance : Inhabited FreeHessianNumbers :=
  ⟨⟨1, 1, 0, 1, 1, 1, le_rfl, one_pos, le_rfl, one_pos, one_pos, le_rfl⟩⟩

/-- **The conclusion of Core `lem:free-hessian` holds with the numbers `c`**, for the numbers `K`
of `thm:minimiser`, the block size `M_c = L^{eMc}`, and the inner domain of `Z` at the block size
`L^m` with the setback `R₁`. Let `V` be a field on `Z` with plaquettes at most `ε` which is one on
the axial tree of `Z`, and let the conditions `eq:free-hessian-smallness` hold with `ℓ = 100 M`,
`C_K = 8 √N B₁ c₁(1/2, δ₁)`. Then `Re 𝖰(δ) ≥ (8 ℓ⁴)⁻¹ ‖δ‖₂²` for every `δ` on the bonds meeting `Λ`
which vanishes on the entry bonds. The norm is the sum over the bonds without the weights `a_n⁴` of
`def:norms`(iv), as in the proof of the Core and in `prop:free-data`.

The condition `(M_c + 1) B₃ ε ≤ a₅` of `eq:free-hessian-smallness` is not needed: the Core uses it
for the expansion `eq:data-expansion` itself. -/
structure MinimiserConstants.IsFreeHessianNumbers {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc m R₁ : ℕ) (c : FreeHessianNumbers) : Prop where
  le_re_freeHessian : ∀ C : CubeSystem, C.L = L → ∀ heMc : eMc ≤ C.mT, eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k), 1 ≤ n →
    ∀ Z Λ : Finset (Site C.size), C.IsFreeDataRegion n hn Z Λ →
    ∀ (V : GField G (C.cellNum n)) (ε : ℝ), C.PlaqSmallOn n hn Z ε V →
    (∀ b ∈ axialTree ((C.cells n hn).pointsIn Z), V b.1 b.2 = 1) →
    500 * Real.sqrt N * C.M * C.R n * ε ≤ min (c.Cd * c.εs) r →
    16 * (8 * Real.sqrt N * c.B₁ * summationC1 L (1 / 2) c.δ₁) *
      (500 * Real.sqrt N * c.B₆ * C.M * C.R n + K.B₃) * (100 * (C.M : ℝ)) ^ 4 * ε ≤ c.a₂ →
    ε ≤ c.εs →
    ∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace hG,
      (∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ) → (∀ b ∈ C.entryBonds n hn Λ, δ b = 0) →
      (8 * (100 * (C.M : ℝ)) ^ 4)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
        ((K.cubeTestParams hr hG C eMc heMc).freeHessian 𝔱 n hn Z m R₁ V δ).re

/-- **The second derivative on the fields of the box**, Core `lem:free-hessian`
(`MinimiserConstants.IsFreeHessianNumbers`), for numbers chosen in the order of the Core: those of
`thm:landau-operators` (`hT`) and `thm:support` (`hbg`), then `K` of `thm:minimiser` above them
(`hmK`, `hRK`, `ha`), then the numbers of the lemma with a lower bound for `M_c`, which collects the
conditions `eq:layer-condition` needed here, and last the cube system. The bound for `M_c` depends
on `K`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_free_hessian [ConnectedSpace G.carrier]
    {L M₀ R₀ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ} (hL : 28 ≤ L) (hR₀ : 21 * L ≤ R₀)
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₀ R₀ ϱb ā₀ cPair c₄ cRS cDiv)
    {m R₁ R₂ : ℕ} {ρ c C' a₀ a₁ B₃ β : ℝ}
    (hbg : RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ c C' a₀ a₁ B₃ β)
    (hB₃ : 0 < B₃) (hm : 2 ≤ m) (hM : M₀ ≤ L ^ m) (hR : 27 + 5 * R₁ ≤ R₂ * L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG)
    (hmK : m ≤ K.eM₁) (hRK : R₂ ≤ K.R₂) (ha : K.a₀v ≤ a₀) :
    ∃ (c : FreeHessianNumbers) (Mc : ℕ), ∀ eMc : ℕ, Mc ≤ L ^ eMc →
      K.IsFreeHessianNumbers hr hG eMc m R₁ c := by
  obtain ⟨Cd, εs, B₆, ϱ, hd, he, hea, h6, Hbase⟩ :=
    hk.exists_free_hessian_base hL hbg hmK hRK ha hB₃
  obtain ⟨a₂, δ₁, B₁, ha₂, hδ₁, hB₁, Hcomp⟩ := exists_freeHessianComparison hL hR₀ hT
  let r₁ := summationR1 L (1 / 2) δ₁
  let Mc := max (L * K.R₂ * K.M₁) (max (R₀ * L ^ m) ⌈max ϱ (max ϱb r₁)⌉₊)
  refine ⟨⟨Cd, εs, B₆, a₂, δ₁, B₁, hd, he, h6, ha₂, hδ₁, hB₁⟩, Mc, fun eMc hMc ↦ ⟨?_⟩⟩
  intro C hCL heMc hM₂ 𝔱 n hn h1 Z Λ h V ε hV ht hs₁ hs₂ hε δ hs hg
  subst L
  obtain ⟨hMK, hMc'⟩ := max_le_iff.mp hMc
  obtain ⟨hM₀, hMr⟩ := max_le_iff.mp hMc'
  have hthr : max ϱ (max ϱb r₁) ≤ ((27 * C.L ^ eMc : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hMr.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
  obtain ⟨hϱ, hthr'⟩ := max_le_iff.mp hthr
  obtain ⟨hϱb, hr₁⟩ := max_le_iff.mp hthr'
  let P := K.cubeTestParams hr hG C eMc heMc
  let D := P.freeSeq n hn Z
  have hMK' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMK
  have hfit : K.Fits D := fits_freeSeq rfl hMK'
  have hZ := h.isUnion.of_dvd (C.pi_side_dvd_r hn)
  have hme : m ≤ eMc := hmK.trans (K.eM₁_le_of_mul_le hMK')
  have hpow : C.L ^ m ≤ K.M₁ := Nat.pow_le_pow_right C.L_pos hmK
  have hcol : (R₂ + 1) * C.L ^ m ≤ C.L ^ eMc := by
    refine (Nat.mul_le_mul ?_ hpow).trans hMK
    have := Nat.mul_le_mul C.three_le_L hRK
    have := K.R₂_pos
    have := Nat.mul_le_mul_right K.R₂ C.three_le_L
    omega
  have h10 : 10 * C.L ^ m < C.L ^ C.mT := (Nat.mul_le_mul_left 10 hpow).trans_lt hfit.ten_mul_lt
  have hw : D.toSeqDom.IsWide (retainedSupportInner D.toSeqDom m R₁ (C.toTorus Z)) :=
    P.isWide_retainedSupportInner_freeSeq (by omega) hR K.M₁_pos hcol hM₂ hZ
  have hM₀' : R₀ * C.L ^ m ≤ 27 * C.L ^ eMc := hM₀.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨w, A₀, hb⟩ := Hbase eMc hMK hϱ C rfl heMc hM₂ 𝔱 n hn Z Λ h V ε hV ht hs₁ hε
  have hε₀ := h.plaqSmallOn_nonneg hV
  have hB := K.B₃_pos.le
  have hreg := h.supportedRegularField_freeMinimiser (P := P) (𝔱 := 𝔱)
    (hk.minimiserHyp_freeSeq rfl heMc hMK' hM₂ hn hZ) hB hV (hε.trans hea)
  have hsep : R₀ ≤ 27 * C.L ^ (eMc - m) := by
    refine le_of_mul_le_mul_right (hM₀'.trans_eq ?_) (pow_pos C.L_pos m)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hme]
  have hdisc := Hcomp m hm hM C.toScales rfl eMc heMc 27 hme hsep hϱb h10 hr₁ D _ hw
    (retained_support_inner_grid D.toSeqDom m R₁ (C.toTorus Z)) Z _ _ _ w _ hb hreg
    (mul_nonneg hB hε₀) n hn δ
  have hpure := h.free_hessian_pure_gauge_inner P hL hT hM₂ K.M₁_pos
    ((Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMK') hfit.two_mul_L_le h1 (by omega) hM hR hcol
    hM₀' hϱb h10 hb.gauge_mem hs hg
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le)
  have hC : 1 ≤ 8 * Real.sqrt N * B₁ * summationC1 C.L (1 / 2) δ₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hB₁)
      (D.toSeqDom.toContSeq.one_le_c1 (by norm_num) hδ₁)
  have hℓ : 1 ≤ 100 * (C.M : ℝ) := by
    have : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
    linarith
  have hnear : ∀ x ∈ nearD D.toSeqDom (D.toSeqDom.ef ⁻¹'
      retainedSupportInner D.toSeqDom m R₁ (C.toTorus Z)), ∀ i,
      SupportCont.Six (PlaqIn (Site.cast D.size_eq_N0 '' (Z : Set (Site C.size)))) i x := by
    rw [← D.ef_preimage_toTorus]
    exact fun x hx i ↦
      six_of_mem_nearD_retainedSupportInner D.toSeqDom m R₁ (C.toTorus Z) hx i
  have hdiff := D.norm_dataActionBracket_sub_le hb hw (hm.trans hme) hfit.two_mul_L_le hnear hdisc
    ha₂ (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hℓ))
    (by positivity) (le_trans (le_of_eq (by ring)) hs₂)
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hdiff)).1
  rw [Complex.sub_re] at hre
  have hsplit : (4 * (100 * (C.M : ℝ)) ^ 4)⁻¹ = 2 * (8 * (100 * (C.M : ℝ)) ^ 4)⁻¹ := by
    rw [mul_inv, mul_inv 8]
    ring
  rw [hsplit, mul_assoc] at hpure
  refine le_trans ?_ (le_sub_iff_add_le.mp hre)
  refine le_trans ?_ (add_le_add_right hpure _)
  linarith

/-- **The numbers of Core `lem:free-hessian` exist** for the numbers of `thm:minimiser` beyond some
thresholds and every large block size `M_c`: the numbers of `thm:landau-operators`
(`retained_landau_operators`) and of `thm:support` (`retained_support`) are chosen first, and give
the thresholds. The inner domain is taken at the block size `L^m` and the setback `R₁` of
`thm:support`. -/
theorem MinimiserConstants.eventually_exists_isFreeHessianNumbers [ConnectedSpace G.carrier]
    {L : ℕ} (hL : 28 ≤ L) (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ (m R₁ : ℕ) (c : FreeHessianNumbers),
      ∀ᶠ eMc in Filter.atTop, K.IsFreeHessianNumbers hr hG eMc m R₁ c := by
  by_cases hodd : Odd L
  swap
  · refine .of_forall fun K ↦ ⟨0, 0, default, .of_forall fun eMc ↦ ⟨fun C hC ↦ ?_⟩⟩
    exact absurd (hC ▸ C.odd_L) hodd
  let S := SeqDom.torus L hodd (by omega)
  obtain ⟨M₀, R₀, -, hR₀, ϱb, hT⟩ := retained_landau_operators S G G.isClosed_mats hG
    G.isConnected_carrier one_pos one_pos one_pos one_pos one_pos
  obtain ⟨m, R₁, R₂, _, _, _, a₀, _, _, hm, hm₂, -, -, hR, ha₀, -, hB₃, -, hbg⟩ :=
    retained_support S hG G.isClosed_mats G.isConnected_carrier one_half_pos one_half_lt_one M₀
  have hR' : 27 + 5 * R₁ ≤ R₂ * L := by
    have h := Nat.mul_le_mul_right (20 + 5 * R₁) hL
    exact le_trans (by change L * _ + 6 ≤ R₂ at hR; omega) (Nat.le_mul_of_pos_right _ (by omega))
  filter_upwards [eventually_isMinimalOrbit, eventually_holds ⟨m, R₂, fun _ _ ↦ a₀, fun _ _ ↦ ha₀⟩]
    with K hK hT'
  obtain ⟨c, Mc, h⟩ := hK.exists_free_hessian hL hR₀ hT hbg (one_pos.trans_le hB₃) hm₂
    (hm.trans (Nat.lt_pow_self (by omega)).le) hR' hT'.e₀_le hT'.R₀_le hT'.a₀v_le
  exact ⟨m, R₁, c, (K.eventually_le_blockSize Mc).mono h⟩

end CoreLean.WilsonLoop
