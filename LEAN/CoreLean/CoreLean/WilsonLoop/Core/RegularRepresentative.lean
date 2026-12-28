module

public import CoreLean.CriticalMembershipArith
public import CoreLean.WilsonLoop.Core.SpaceStabilityII
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# A pair with a regular gauge field in the space of its scale

## Main statements

* `exists_derived_of_plaq` bounds the derived configurations of the real part.
* `exists_derived_disc_estimate` and `exists_derivedBounds_of_small_form` control the
  change along a complex line.
* `exists_derived_of_regular` gives condition (iv) on the closed union of the fine cells.
* `exists_regularRepresentative` gives common constants for Core `prop:space-stability`(ii)
  and `lem:regular-representative`, keeping the specified real part and form.

## Implementation notes

On each union of cubes we use the minimal orbit at the smaller scale of the data, and a
chart at a positive radius, even for flat data. On the disc we can use a fixed
small radius in field space for both inputs to the crude bound. Schwarz then costs a
constant times `(a_m / a_j) s`, uniformly in the two radii of the pair space.

## References

Core `def:pair-space`, `eq:pair-space-derived`, `prop:regular-averages`,
`prop:space-stability`(ii), `eq:regular-representative`, `lem:regular-representative`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean

open Lattices SequenceAverages SequenceOperators LatticePaths RetainedSmallField
  RetainedVariational RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)

namespace RetainedSmallField

/-- **The derived configurations of the gauge field** (Core `lem:regular-representative`).
For small `t`, the plaquette bound alone gives charts and the bounds of (iv) with
`2 L² B₃ t`. Upstream's `union_base_orbit` costs `L²` on the data, but `union_U0_bounds`
uses the full unit `a_m` on the interior, saving the factors `L⁶` and `L⁹`. -/
theorem exists_derived_of_plaq (hP₀ : P₀.Good) :
    ∃ a : ℝ, 0 < a ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 9 ≤ S.L →
    ∀ {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {t : ℝ} {U : Config N (SequenceAverages.N0 S)},
      0 ≤ t → t ≤ a → LatticeKappa.IsGField G U →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (a0 S / sp S.L S.k j) ^ 2) →
      DerivedCharts S Q.P Q.mc Q.mc_le Q.m₁_le j X U U ∧
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X (2 * (S.L : ℝ) ^ 2 * Q.P.B₃ * t) U U := by
  obtain ⟨c, _, hc, _, chart⟩ :=
    union_disc_chart G hG G.isClosed_mats G.isConnected_carrier R₀ P₀ hP₀
  obtain ⟨r, hr, orbit⟩ := union_base_orbit G hG G.isClosed_mats R₀ P₀ hP₀
  have hv := hP₀.2.2.2.2.1
  have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  let a := min (min c r) (P₀.aV1 / 2) / (R₀.L : ℝ) ^ 2
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, ha, ?_⟩
  intro S Q e hSame hϱ h9 j X t U ht hta hU hp
  have hM := Q.two_mul_mul_pow_mc_le h9
  have hmc := Q.mc_add_two_le
  have hgrid := fun {m : ℕ} (hm : 1 ≤ m) (hk : m ≤ S.k) {Z} ↦
    isCubeUnion_gridSide_succ S (a := S.mM) (b := Q.mc) (by omega) hm
      (Nat.add_le_add Q.mc_le hk) (Z := Z)
  have hsmall : (S.L : ℝ) ^ 2 * t ≤ min (min c r) (Q.P.aV1 / 2) := by
    rw [hSame.2.2.2.2.1, e]
    exact (le_div_iff₀' (by positivity)).mp hta
  rw [le_min_iff, le_min_iff] at hsmall
  obtain ⟨⟨htc, htr⟩, htv⟩ := hsmall
  -- The chart at zero deviation, using a positive bound on the zero form.
  have charts : DerivedCharts S Q.P Q.mc Q.mc_le Q.m₁_le j X U U := by
    intro m hm hmj hk Z hZX hZ
    have hL' : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hd := chart S Q e hSame hϱ hM m hk m hm (Nat.add_le_add Q.mc_le hk) Z
      (hgrid hm hk hZ) U hU t (c / S.L) ht (by positivity) htc
      (mul_div_cancel₀ _ hL'.ne').le
      (fun μ ν x hne h ↦ (hp μ ν x hne (plaqIn_mono S (preimage_mono hZX) h)).trans
        (sq_ratio_mono S ht (S.sp_mono hmj))) 1 one_pos (fun _ ↦ 0)
      (fun _ _ ↦ analyticAt_const) (fun _ _ _ _ _ ↦
        ⟨G.lie_subset_lieC G.zero_mem_lie, by
          simp only [Pi.zero_apply, norm_zero, mul_zero]
          positivity⟩)
    obtain ⟨d, -⟩ := hd
    erw [smul_zero, RelativeAverage.moveC_zero U] at d
    exact ⟨⟨d.toDerived⟩, ⟨d.toDerived⟩⟩
  refine ⟨charts, ?_⟩
  intro m hm hmj hk Z hZX hZ
  have hd := (charts m hm hmj hk Z hZX hZ).1
  refine ⟨hd.derivedHypotheses, hd.derivedHypotheses, fun W hW ↦ ?_⟩
  rw [or_self] at hW
  obtain ⟨d, hd'⟩ := hd.exists_derivedMinimiser_eq
  rw [hW, hd', d.config_eq_of_derivedDeviation_eq_zero (derivedDeviation_self _)]
  -- Keep the square of the scale ratio in the data of U.
  have ham := Lattices.sp_pos (k := S.k) S.Lpos m
  have haj := Lattices.sp_pos (k := S.k) S.Lpos j
  let l := sp S.L S.k m / sp S.L S.k j
  have hl : 0 < l := div_pos ham haj
  have hl1 : l ≤ 1 := (div_le_one haj).2 (S.sp_mono hmj)
  have hl2 : l ^ 2 ≤ l := pow_le_of_le_one hl.le hl1 (by norm_num)
  have hlt : (S.L : ℝ) ^ 2 * (l ^ 2 * t) ≤ (S.L : ℝ) ^ 2 * t :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht (hl2.trans hl1)) (sq_nonneg _)
  have ho := orbit S Q e hSame hϱ hM m hk m hm (Nat.add_le_add Q.mc_le hk) Z (hgrid hm hk hZ)
    U (l ^ 2 * t) (by positivity) (hlt.trans htr) (by linarith only [hlt, htv]) hU
    (fun μ ν x hne h ↦ (hp μ ν x hne (plaqIn_mono S (preimage_mono hZX) h)).trans_eq
      (CriticalMembershipArith.derived_bounds ht ham (S.sp_mono hmj)).1)
  obtain ⟨hp₀, hj₀⟩ :=
    union_U0_bounds G.isClosed_mats G.isConnected_carrier S Q hM hm hk d.toSupport ho
  have hB : 0 ≤ Q.P.B₃ := by
    rw [hSame.2.2.2.2.2.1]
    exact zero_le_one.trans hP₀.2.2.2.2.2.1
  have hbound : Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * (l ^ 2 * t))) ≤
      l * (2 * (S.L : ℝ) ^ 2 * Q.P.B₃ * t) := by
    calc
      _ ≤ Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * (l * t))) := by gcongr
      _ = _ := by ring
  have hsub : fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z) ⊆
      fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z) := by
    have hfit := ellT_eq_gridSide S (m := S.mM) (j := m - 1) (by have := S.mM_le; omega)
    exact fun _ h ↦ tilde_tildeNeg_two S (gridSide_pos S S.mM (m - 1))
      (by have := S.Lpos; positivity) hfit Z (Or.inl h)
  exact ⟨fun μ ν x hne h ↦ (hp₀ μ ν x hne (plaqIn_mono S hsub h)).trans
    (mul_le_mul_of_nonneg_right hbound (sq_nonneg _)),
    fun μ x hx ↦ (hj₀ μ x ⟨hsub hx.1, hsub hx.2⟩).trans hbound⟩

/-! ### The disc of configurations -/

/-- **Schwarz on a line through the real part** (Core `lem:regular-representative`,
`prop:space-stability`(ii)). Take both radii in the crude bound equal to the fixed
number `a`. The two norms in the units of order `m` then increase by at most `D / R`.
The form only needs a sup bound on the bonds of the union of cubes. -/
theorem exists_derived_disc_estimate (hP₀ : P₀.Good) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 9 ≤ S.L →
    ∀ {m : ℕ}, 1 ≤ m → ∀ (hk : m ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (m - 1)) Z →
    ∀ {U : Config N (SequenceAverages.N0 S)}, LatticeKappa.IsGField G U →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ a * (a0 S / sp S.L S.k m) ^ 2) →
    ∀ {R : ℝ}, 1 < R → ∀ A : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
        A μ x ∈ G.lieC ∧ R * (sp S.L S.k m * ‖A μ x‖) ≤ a) →
      let V := AverageHolo.moveC U (aC S • A)
      let W := derivedMinimiser S hG Q.P Q.mc m hk Q.mc_le Q.m₁_le Z U
      let Y := fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)
      DerivedHypotheses S hG Q.P Q.mc m hk Q.mc_le Q.m₁_le Z U V ∧
      (∀ μ ν x, μ ≠ ν → PlaqIn Y μ ν x →
        hs ((plaq (W V) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          hs ((plaq (W U) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) +
            D / R * (a0 S / sp S.L S.k m) ^ 2) ∧
      (∀ μ x, x ∈ bondsOf Y μ →
        sp S.L S.k m ^ 3 * ‖current (aC S) hG (W V) μ x‖ ≤
          sp S.L S.k m ^ 3 * ‖current (aC S) hG (W U) μ x‖ + D / R) := by
  obtain ⟨c, K, r, C, hc, _, hr, hC, disc⟩ :=
    union_disc_bound G hG G.isClosed_mats G.isConnected_carrier R₀ P₀ hP₀
  obtain ⟨d, hd, defined⟩ := union_derived_def G hG G.isClosed_mats R₀ P₀ hP₀
  -- All the smallness conditions are linear in a.
  let L : ℝ := R₀.L
  let B := P₀.B₃ * (2 * L ^ 2)
  let E := P₀.Cmm * (K * L)
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hm := lt_min hc hd
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have ev := eventually_const_mul_le_nhdsGT_zero (α := ℝ)
  obtain ⟨a, ha, hL₂, hL, hv, hNB, hB, hrB, hE, hNE, hrE, hCE⟩ :=
    (hpos.and <| (ev (L ^ 2) hm).and <| (ev L hm).and <|
      (ev (2 * L ^ 2) hP₀.2.2.2.2.1).and <|
      (ev (Real.sqrt N * B) (by norm_num : (0 : ℝ) < 1 / 512)).and <|
      (ev B (by positivity : (0 : ℝ) < 1 / (48 * Real.sqrt N))).and <|
      (ev (L ^ 2 * B) (by positivity : 0 < 2 * r)).and <|
      (ev E (by norm_num : (0 : ℝ) < 1 / 512)).and <|
      (ev E (by positivity : (0 : ℝ) < 1 / (48 * Real.sqrt N))).and <|
      (ev (L * E) (half_pos hr)).and (ev (C * (L * E)) (by norm_num : (0 : ℝ) < 1 / 8))).exists
  let b := B * a
  let z := E * a
  let dp := 2 * (Real.sqrt N * (2 * Real.sqrt N * (b + 10 * z)))
  let di := 2 * (2 * (b + z + 512 * N * (2 * z * (z + b) + z ^ 3)))
  let D := max 1 (max dp di)
  refine ⟨a, D, ha, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro S Q hL' hSame hϱ h9 m h1 hk Z hZ U hU hp R hR A hA
  have hM := Q.two_mul_mul_pow_mc_le h9
  have hmk := Nat.add_le_add Q.mc_le hk
  have hZ' := isCubeUnion_gridSide_succ S (by have := Q.mc_add_two_le; omega) h1 hmk hZ
  have eL : (S.L : ℝ) = L := by rw [hL']
  have eb : Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * a)) = b := by
    rw [hSame.2.2.2.2.2.1, eL]; simp only [b, B, mul_assoc]
  have ez : Q.P.Cmm * (K * ((S.L : ℝ) * a)) = z := by
    rw [hSame.2.2.2.2.2.2.2.2.2.2.1, eL]; simp only [z, E, mul_assoc]
  rw [← eL] at hL₂ hL
  have ham := Lattices.sp_pos (k := S.k) S.Lpos m
  have hR₀ := one_pos.trans hR
  refine ⟨defined S Q hL' hSame hϱ hM m hk m h1 hmk Z hZ' U A a a ha.le ha
    (le_min_iff.mp hL₂).2 (le_min_iff.mp hL).2 hU hp (fun μ x hx ↦
      (le_mul_of_one_le_left (by positivity) hR.le).trans (hA μ x hx).2), ?_⟩
  have hline : ∀ τ : ℂ, ‖τ‖ < R → ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      (τ • A) μ x ∈ G.lieC ∧ sp S.L S.k m * ‖(τ • A) μ x‖ ≤ a := by
    intro τ hτ μ x hx
    obtain ⟨hmem, hbound⟩ := hA μ x hx
    refine ⟨(G.lieCSubmodule hG).smul_mem τ hmem, ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_left_comm]
    exact (mul_le_mul_of_nonneg_right hτ.le (by positivity)).trans hbound
  obtain ⟨hP, hJ⟩ := disc S Q hL' hSame hϱ hM m h1 hk m h1 hmk Z hZ' U hU a a ha.le ha
    (le_min_iff.mp hL₂).1 (le_min_iff.mp hL).1
    (by rw [hSame.2.2.2.2.1, eL, ← mul_assoc]; exact hv)
    (by rw [eb]; simpa only [mul_assoc] using hNB)
    (by rw [eb]; exact hB) (by rw [eb, eL]; simpa only [mul_assoc] using hrB)
    (by rw [ez]; exact hE) (by rw [ez]; exact hNE)
    (by rw [ez, eL]; simpa only [mul_assoc] using hrE)
    (by rw [ez, eL]; simpa only [mul_assoc] using hCE)
    hp R hR (fun τ ↦ τ • A) (fun _ _ ↦ analyticAt_id.smul analyticAt_const) hline
  simp only [one_smul, zero_smul, smul_zero, RelativeAverage.moveC_zero, eb, ez] at hP hJ
  refine ⟨fun μ ν x hne hx ↦ (hP μ ν x hne hx).trans (add_le_add le_rfl ?_),
    fun μ x hx ↦ (hJ μ x hx).trans (add_le_add le_rfl ?_)⟩
  · have hdp : dp ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdp hR₀.le)
      (sq_nonneg _))
    unfold dp
    exact le_of_eq (by ring)
  · exact div_le_div_of_nonneg_right
      (show di ≤ D from (le_max_right _ _).trans (le_max_right _ _)) hR₀.le

/-- **Passing from half the bound to the full bound** (Core `lem:regular-representative`).
If the real part satisfies (iv) with half the constant and has small plaquettes, a form
of size `s ≤ c α₀` in the unit of scale `j` gives the full bounds. No first differences
of the form or conditions on the second entry are needed here. -/
theorem exists_derivedBounds_of_small_form (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 9 ≤ S.L →
    ∀ {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ s : ℝ} {U : Config N (SequenceAverages.N0 S)},
      0 ≤ α₀ → α₀ ≤ a → 0 ≤ s → s ≤ c * α₀ → LatticeKappa.IsGField G U →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ a * (a0 S / sp S.L S.k j) ^ 2) →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X (α₀ / 2) U U →
    ∀ A : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ →
        A μ x ∈ G.lieC ∧ sp S.L S.k j * ‖A μ x‖ ≤ s) →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ U (AverageHolo.moveC U (aC S • A)) := by
  obtain ⟨a, D, ha, hD, disc⟩ := exists_derived_disc_estimate G hG R₀ P₀ hP₀
  refine ⟨a, min (1 / 2) (a / (2 * D)), ha, by positivity, ?_⟩
  intro S Q e hSame hϱ h9 j X α₀ s U hα hαa hs hsc hU hp hbase A hA
  have haj := Lattices.sp_pos (k := S.k) S.Lpos j
  have full := hbase.mono (half_le_self hα)
  rcases hs.eq_or_lt with he | hs
  · -- At s = 0 the configurations agree on every bond of X.
    refine full.anti_congr Subset.rfl (fun _ _ _ ↦ rfl) ?_
    intro μ x hx
    have h : A μ x = 0 := norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right ((hA μ x hx).2.trans_eq he.symm) haj)
    rw [AverageHolo.moveC, Pi.smul_apply, Pi.smul_apply, h, smul_zero, smul_zero,
      expU_zero, one_mul]
  intro m hm hmj hk Z hZX hZ
  have ham := Lattices.sp_pos (k := S.k) S.Lpos m
  let l := sp S.L S.k m / sp S.L S.k j
  have hl : 0 < l := div_pos ham haj
  have hl1 : l ≤ 1 := (div_le_one haj).2 (S.sp_mono hmj)
  let R := a / (l * s)
  have hR : 1 < R := by
    have hsa := hsc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hα)
    unfold R
    rw [one_lt_div (by positivity)]
    exact (mul_le_of_le_one_left hs.le hl1).trans_lt (by linarith only [hsa, ha, hαa])
  have hbudget : D / R ≤ l * (α₀ / 2) := by
    have hsD := hsc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hα)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hsD
    unfold R
    rw [div_div_eq_mul_div, div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hsD hl.le]
  have hsub : fineSet S Z ⊆ fineSet S X := preimage_mono hZX
  obtain ⟨hv, hP, hJ⟩ := disc S Q e hSame hϱ h9 hm hk hZ hU
    (fun μ ν x hne h ↦ (hp μ ν x hne (plaqIn_mono S hsub h)).trans
      (sq_ratio_mono S ha.le (S.sp_mono hmj))) hR A (by
        intro μ x hx
        obtain ⟨hmem, hb⟩ := hA μ x ⟨hsub hx.1, hsub hx.2⟩
        refine ⟨hmem, ?_⟩
        calc
          _ = R * (l * (sp S.L S.k j * ‖A μ x‖)) := by
            rw [← mul_assoc l, div_mul_cancel₀ _ haj.ne']
          _ ≤ R * (l * s) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb hl.le) (one_pos.trans hR).le
          _ = a := div_mul_cancel₀ _ (by positivity))
  obtain ⟨hu, _, hW⟩ := hbase m hm hmj hk Z hZX hZ
  refine ⟨hv, hu, fun W h ↦ ?_⟩
  rcases h with rfl | h
  · obtain ⟨hP₀', hJ₀⟩ := hW _ (Or.inr rfl)
    refine ⟨fun μ ν x hne hx ↦ (hP μ ν x hne hx).trans ?_,
      fun μ x hx ↦ (hJ μ x hx).trans ?_⟩
    · refine (add_le_add (hP₀' μ ν x hne hx)
        (mul_le_mul_of_nonneg_right hbudget (sq_nonneg _))).trans_eq ?_
      unfold l
      ring
    · refine (add_le_add (hJ₀ μ x hx) hbudget).trans_eq ?_
      unfold l
      ring
  · exact (full m hm hmj hk Z hZX hZ).2.2 W (Or.inr h)

end RetainedSmallField

namespace WilsonLoop

-- In `eq:regular-representative` the real constant is at most the radius, both for
-- the stated ninth power and for the second power used in the derived estimate.
private theorem le_of_four_mul_pow_mul_le {L B₃ t α₀ : ℝ} {n : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B₃)
    (ht : 0 ≤ t) (h : 4 * L ^ n * B₃ * t ≤ α₀) : t ≤ α₀ :=
  (le_mul_of_one_le_left ht (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)) hB)).trans h

/-- **Condition (iv) for a regular first entry** (Core `lem:regular-representative`).
The real plaquettes, the sup bound on the form and the representation suffice. In
particular this applies without choosing gauges on boxes or bounding the second entry.
The factor `4 L²` suffices here by `exists_derived_of_plaq`. -/
theorem exists_derived_of_regular (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G),
      C.L = R₀.L → P.setting.consts.SameNumbers P₀ → 9 ≤ C.L →
    ∀ {j : ℕ} {X : Finset (Site C.size)} {α₀ t s : ℝ} {q : PairOn N X} {U : SupportField G X}
      {A' : Form1 N C.size}, α₀ ≤ a → 0 ≤ t → 0 ≤ s →
      4 * (C.L : ℝ) ^ 2 * P₀.B₃ * t ≤ α₀ → s ≤ c * α₀ →
      (∀ b, q.U b = expU ((Complex.I * C.spacing 0) • A' b.1.1 b.1.2) * (U b).val) →
      (∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
        (plaqDev (U.extend 1) (x, μ, ν) : ℝ) ≤ t * (C.spacing 0 / C.spacing j) ^ 2) →
      (∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC) →
      (∀ b ∈ bondsIn X, C.spacing j * ‖A' b.1 b.2‖ ≤ s) →
      P.setting.Derived j X α₀ (U.extend 1).toConfig q.toConfig := by
  obtain ⟨b, hb, real⟩ := exists_derived_of_plaq G hG R₀ P₀ hP₀
  obtain ⟨d, f, hd, hf, line⟩ := exists_derivedBounds_of_small_form G hG R₀ P₀ hP₀
  refine ⟨min b d, f, by positivity, hf, ?_⟩
  intro C P e hSame h9 j X α₀ t s q U A' h₀a ht hs₀ ht₀ hsf heq hp hmem hA
  have htα := le_of_four_mul_pow_mul_le (by exact_mod_cast (show 1 ≤ C.L by omega))
    hP₀.2.2.2.2.2.1 ht ht₀
  obtain ⟨h₀b, h₀d⟩ := le_min_iff.mp h₀a
  -- Read the real part and form on the fine sites of the closed union of cells.
  let D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)
  have hX := D.ef_preimage_toTorus X
  have hϱ : P.setting.consts.ϱ ≤ P.setting.pair.layer.ϱb := P.setting.layer_ϱb.ge
  have hU := (LatticeKappa.isGField_cast D.size_eq_N0).2 (U.extend 1).isGField_toConfig
  have hp' : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet D.toSeqDom (C.toTorus X)) μ ν x →
      hs ((plaq ((U.extend 1).toConfig.cast D.size_eq_N0) μ ν x :
        Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        t * (a0 D.toSeqDom / sp D.toSeqDom.L D.toSeqDom.k j) ^ 2 := by
    intro μ ν x hne hx
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    rw [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
    have := hp x μ ν hne ((plaqIn_fineSet_cast_iff hX).1 hx)
    rwa [coe_plaqDev] at this
  -- Condition (iv) at the real part with half the constant.
  obtain ⟨charts, bounds⟩ := real D.toSeqDom P.setting.pair e hSame hϱ h9 (j := j)
    ht (htα.trans h₀b) hU hp'
  have half : 2 * (D.toSeqDom.L : ℝ) ^ 2 * P.setting.consts.B₃ * t ≤ α₀ / 2 := by
    rw [hSame.2.2.2.2.2.1, le_div_iff₀ (by norm_num)]
    change 2 * (C.L : ℝ) ^ 2 * P₀.B₃ * t * 2 ≤ α₀
    calc
      _ = 4 * (C.L : ℝ) ^ 2 * P₀.B₃ * t := by ring
      _ ≤ _ := ht₀
  have base : P.setting.Derived j X (α₀ / 2) (U.extend 1).toConfig (U.extend 1).toConfig :=
    ⟨charts, bounds.mono half⟩
  -- The complex change uses only the bound with s.
  have hV := line D.toSeqDom P.setting.pair e hSame hϱ h9 (j := j) (X := C.toTorus X)
    (ht.trans htα) h₀d hs₀ hsf hU
    (fun μ ν x hne hx ↦ (hp' μ ν x hne hx).trans
      (mul_le_mul_of_nonneg_right (htα.trans h₀d) (sq_nonneg _))) base.2
    (Form1.cast D.size_eq_N0 A') (by
      intro μ x hx
      obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
      have hbx := (cast_mem_supportBondSet_of_eq hX).1 hx
      rw [Form1.cast_apply_cast, D.sp_toSeqDom]
      exact ⟨hmem (μ, x) hbx, hA (μ, x) hbx⟩)
  apply CorePairSetting.derived_of_derivedBounds base
  refine hV.anti_congr (V' := q.toConfig.cast D.size_eq_N0) Subset.rfl (fun _ _ _ ↦ rfl) ?_
  intro μ x hx
  obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
  have hbx := (cast_mem_supportBondSet_of_eq hX).1 hx
  rw [AverageHolo.moveC, Pi.smul_apply, Pi.smul_apply, Form1.cast_apply_cast,
    Config.cast_apply_cast, Config.cast_apply_cast, SupportField.toConfig_extend_of_mem U hbx,
    PairOn.toConfig_of_mem q hbx, heq, smul_smul, aC, D.a0_toSeqDom]

/-- **A pair with a regular gauge field in the space of its scale**
(Core `lem:regular-representative`). The same `a₆, c₁₅` work for the moves of
`prop:space-stability`(ii) (first conjunct) and the regular representatives (second
conjunct). Conditions (a)–(c) with `eq:regular-representative` give all four conditions
of `def:pair-space`, with the given `U` and `A'`. Thus the pair belongs to
`pairSpace P j X α₀ α₁ α₀`.

As in `exists_spaceStability_ii`, we allow nonnegative radii and arbitrary sets of fine
sites. The boxes of (a) are in the covering lattice even when they wrap around the torus.
The proof works without the separate hypothesis `t ≤ c₂` (`regAvgSmallConst`). We choose
`a₆` small enough for the regular averages in `union_base_orbit` and use `t ≤ α₀ ≤ a₆`. -/
theorem exists_regularRepresentative (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ a₆ ≤ spaceStabilityC13 N / 2 ∧ 0 < c₁₅ ∧
    ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      (∀ {ρ : ℝ} {q : PairOn N X} {U : SupportField G X} {A' A : Form1 N C.size}
          {ψ : Form0 N C.size}, ρ ≤ c₁₅ * min α₀ α₁ → IsHalfRepMove P j X α₀ α₁ ρ q U A' A ψ →
        ∃ A'' : Form1 N C.size, IsPairSpaceRep C G P.βd P.Br j α₀ α₁ α₀
            (q.move (C.spacing 0) P.setting.hG A ψ) U A'' ∧
          P.setting.Derived j X α₀ (U.extend 1).toConfig
            (q.move (C.spacing 0) P.setting.hG A ψ).toConfig) ∧
      (∀ {t s : ℝ} {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size},
        0 ≤ t → 0 ≤ s → 4 * (C.L : ℝ) ^ 9 * P₀.B₃ * t ≤ α₀ → s ≤ c₁₅ * min α₀ α₁ →
        (∀ b, q.U b = expU ((Complex.I * C.spacing 0) • A' b.1.1 b.1.2) * (U b).val) →
        -- (a) The real plaquettes and the gauges on covering boxes.
        (∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
          (plaqDev (U.extend 1) (x, μ, ν) : ℝ) ≤ t * (C.spacing 0 / C.spacing j) ^ 2) →
        (∀ B : CoverBox, B.IsUnionOfCubes (C.L ^ (C.eM + j)) →
          B.side ≤ 20 * C.L * C.M * C.L ^ j → (∀ z ∈ B.sites, ofs 0 z ∈ X) →
          HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig B.sites (C.spacing j)
            (B.side * C.spacing 0 / C.spacing j * P.Br * t)) →
        -- (b) The form and its first differences.
        (∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC) →
        (∀ b ∈ bondsIn X, C.spacing j * ‖A' b.1 b.2‖ ≤ s) →
        (∀ x μ ν, plaqCorners x μ ν ⊆ X →
          C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) x‖ ≤ α₁) →
        -- (c) The complex plaquettes and second entry.
        (∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
          hs ((plaq q.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
            α₀ * (C.spacing 0 / C.spacing j) ^ 2) →
        (∀ b, q.J b ∈ G.lieC) →
        HasDivergenceSize G C.toScales (U.extend 1).toConfig X j P.βd α₀ q.J →
        IsPairSpaceRep C G P.βd P.Br j α₀ α₁ α₀ q U A' ∧
          P.setting.Derived j X α₀ (U.extend 1).toConfig q.toConfig) := by
  obtain ⟨a, c, ha, ha13, hc, move⟩ := exists_spaceStability_ii G hG R₀ P₀ hP₀
  obtain ⟨b, f, hb, hf, regular⟩ := exists_derived_of_regular G hG R₀ P₀ hP₀
  refine ⟨min a b, min c (min f 1), by positivity, (min_le_left _ _).trans ha13,
    by positivity, ?_⟩
  intro C P e hSame h28 j X α₀ α₁ h₀ h₁ h₀a h₁a
  have hmin := le_min h₀ h₁
  constructor
  · intro ρ q U A' A ψ hρ h
    exact move P e hSame h28 h₀ h₁ (h₀a.trans (min_le_left _ _)) (h₁a.trans (min_le_left _ _))
      (hρ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmin)) h
  intro t s q U A' ht hs₀ ht₀ hs₁ heq hp hbox hmem hA hgrad hq hJ hsize
  have hB := hP₀.2.2.2.2.2.1
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast (show 1 ≤ C.L by omega)
  have htα := le_of_four_mul_pow_mul_le hL hB ht ht₀
  have hs' := hs₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmin)
  have hsα := hs'.trans ((mul_le_of_le_one_left hmin (min_le_right _ _)).trans
    (min_le_right _ _))
  have hsf : s ≤ f * α₀ :=
    hs'.trans (mul_le_mul (min_le_left _ _) (min_le_left _ _) hmin hf.le)
  -- Conditions (i)–(iii).
  refine ⟨{
    eq := heq
    plaq_le := fun x μ ν hne hx ↦ (hp x μ ν hne hx).trans
      (mul_le_mul_of_nonneg_right htα (sq_nonneg _))
    box := fun B hB hside hX ↦ (hbox B hB hside hX).mono_const
      (mul_le_mul_of_nonneg_left htα (boxFactor_nonneg C B j P.Br_nonneg))
    form_mem := hmem
    form_le := fun b hb ↦ (hA b hb).trans hsα
    grad_le := hgrad
    plaq_pair_le := hq
    J_mem := hJ
    size := hsize }, ?_⟩
  have ht₂ : 4 * (C.L : ℝ) ^ 2 * P₀.B₃ * t ≤ α₀ := by
    have := zero_le_one.trans hB
    refine le_trans ?_ ht₀
    gcongr
    norm_num
  exact regular P e hSame (by omega) (h₀a.trans (min_le_right _ _)) ht hs₀ ht₂ hsf
    heq hp hmem hA

end WilsonLoop

end CoreLean
