module

public import CoreLean.WilsonLoop.Core.PlainChainPairSource
public import CoreLean.WilsonLoop.Core.ChainEntryForms
public import CoreLean.WilsonLoop.Core.SequenceLayers
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# The pair of the plain chain

## Main statements

* `EvaluationRadii.plain_layer_le` retains half the layer margin in the exterior
  calculation of `prop:membership-chain`.
* `Label.AreSmallOld.plain_pair` gives the four explicit conditions with one
  triple of forms on the whole domain.

## Implementation notes

The layer of the reading domain is i and that of the new sequence is m.
The factor d is indexed by i, even when m exceeds j. The pointwise estimate
allows subtraction of κ/2 on a layer drop, so in particular one may subtract
κ 2⁻⁽ⁿ⁻ᵐ⁾/2. For the layer representation we use the uniform weight 2⁻⁽ⁿ⁻ⁱ⁾.

## References

Core `lem:chain-far`, `prop:membership-chain`(a), `eq:excess-room`, `eq:chain-entry`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {ρ : EvaluationRadii} {β Cα c d e : ℝ} {i j m n : ℕ}

namespace EvaluationRadii

/-- The factors of the plain pair in Core `lem:chain-far`. For `w = 0` these
are the two alternatives of `chainBounds`. -/
def plainFactor (ρ : EvaluationRadii) (β : ℝ) (n j i : ℕ) (w : ℝ) : ℝ :=
  (if j < n then ρ.θ * layerFactor β j i else layerFactorPlus ρ.θ β j i) -
    layerMargin β ρ.θ * w / 2

/-- **The layer comparison with room**, Core `lem:chain-far`. The excess is
measured in the new unit. This also covers m > j. -/
theorem plain_layer_le (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 4) (hL : 4 ≤ C.L)
    (hi : i ≤ j) (hj : j ≤ n) (him : i ≤ m)
    {r : ℕ → ℝ} (hr : 0 ≤ r i) (hm : 0 ≤ r m)
    (hg : i < m → r m ≤ 3 / 4 * 2 ^ (m - i) * r i)
    (he : e ≤ layerMargin β ρ.θ * 2⁻¹ ^ (n - m) * r m / 16)
    {w : ℝ} (hw : w ≤ chainWeight n m i) :
    C.spacing i / C.spacing m * (ρ.θ * layerFactor β n m * r m + e) ≤
      ρ.plainFactor β n j i w * r i := by
  have hk := layerMargin_nonneg hβ (by linarith) ρ.θ_pos.le ρ.θ_lt_one.le
  have hq := div_nonneg (C.spacing_pos i).le (C.spacing_pos m).le
  have hu : C.spacing i / C.spacing m * (2⁻¹ ^ (n - m) * r m) ≤ chainWeight n m i * r i := by
    rcases him.eq_or_lt with h | h
    · subst i
      rw [div_self (C.spacing_pos m).ne', one_mul, chainWeight, ite_eq_left rfl]
    rw [chainWeight, ite_eq_right h.ne, one_mul, C.spacing_div_spacing_eq_inv_pow him,
      inv_mul_le_iff₀ (by positivity)]
    exact (mul_le_of_le_one_left hm (pow_le_one₀ (by norm_num) (by norm_num))).trans
      ((hg h).trans (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (by positivity) (by norm_num : (3 : ℝ) / 4 ≤ 1)).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ C.L)) _)) hr))
  rw [mul_add, plainFactor, sub_mul, le_sub_iff_add_le, add_assoc]
  apply chain_layer_le hβ hβ' hL hi hj him hr hm hg
  have hw' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hk) hr
  linarith only [mul_le_mul_of_nonneg_left he hq, mul_le_mul_of_nonneg_left hu hk, hw',
    mul_nonneg (mul_nonneg hk (chainWeight_nonneg n m i)) hr]

/-- **The three excesses** of (E1), (E3) and (E4) in `lem:chain-far`, before
conversion to the domain unit. -/
theorem plain_excess_bounds (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hα : 1 ≤ Cα)
    (hρ : ρ.ρ₀ m ≤ Cα * ρ.ρ₁ m) (he : 0 ≤ e) (hc : 0 ≤ c * e)
    (hroom : e ≤ ρ.excessRoom β c d Cα * 2⁻¹ ^ (n - m) * ρ.ρ₀ m / 8) :
    c * e ≤ layerMargin β ρ.θ * 2⁻¹ ^ (n - m) * ρ.ρ₀ m / 16 ∧
    2 * (c * e) ≤ layerMargin β ρ.θ * 2⁻¹ ^ (n - m) * ρ.ρ₁ m / 16 ∧
    c * e ≤ layerMargin β ρ.θ * 2⁻¹ ^ (n - m) * (ρ.ρ₀ m / ρ.CJ) / 16 := by
  have hk := layerMargin_nonneg hβ hβ' ρ.θ_pos.le ρ.θ_lt_one.le
  obtain ⟨p, f, s⟩ := excessRoom_bounds (w := 2⁻¹ ^ (n - m) / 8) (β := β)
    hα hρ (le_max_left c d) he hc (by positivity) (by linarith only [hroom])
  exact ⟨by linarith only [p, hc], by linarith only [f, hc], by linarith only [s, hc]⟩

end EvaluationRadii

variable {P : PairSpaceParams N C G} {X : Finset (Site C.size)}
  {U : GField G C.size} {V W : Config N C.size} {A δ : Form1 N C.size}
  {F H : SecondEntryForms N C.size} {x : Site C.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "η" => C.spacing 0

/-- **The exterior calculation at one site of the plain pair**, Core
`prop:membership-chain`(a). The weight can be 2⁻⁽ⁿ⁻ᵐ⁾ for every i ≤ m.
Only the first site of a Hölder pair is restricted to the layer. -/
theorem plain_pair_at (hβ : P.β ≤ 1 / 4) (hL : 4 ≤ C.L)
    (hi : i ≤ j) (hj : j ≤ n) (him : i ≤ m) (hm : m ≤ n)
    (hg₀ : RadiusGrowth ρ.ρ₀) (hg₁ : RadiusGrowth ρ.ρ₁)
    (hα : 1 ≤ Cα) (hρ : ρ.ρ₀ m ≤ Cα * ρ.ρ₁ m)
    (he : 0 ≤ e) (hroom : e ≤ ρ.excessRoom P.β c d Cα * 2⁻¹ ^ (n - m) * ρ.ρ₀ m / 8)
    (hA : unitNorm U.toConfig A (C.spacing i) x ≤ 1 / 512)
    (hd : unitNorm U.toConfig δ (C.spacing i) x ≤ 1 / 32)
    (hδ : unitNorm U.toConfig δ (C.spacing m) x ≤ c * e)
    (hp : ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
      hs ((plaq U.toConfig μ ν x : Mat) - 1) ≤
        (ρ.scaledBounds P.β n).plaq m * (η / C.spacing m) ^ 2 ∧
      hs ((plaq V μ ν x : Mat) - 1) ≤
        (ρ.scaledBounds P.β n).plaq m * (η / C.spacing m) ^ 2 ∧
      hs ((plaq W μ ν x : Mat) - (plaq V μ ν x : Mat)) ≤ c * e * (η / C.spacing m) ^ 2)
    (hf : IsFieldOfSizeOn C.toScales U.toConfig X {x} m ((ρ.scaledBounds P.β n).form m) A)
    (hsz : F.IsOfSizeOn U.toConfig X {x} m P.βd ((ρ.scaledBounds P.β n).size m))
    (hH : H.IsOfSizeOn U.toConfig X {x} m P.βd (c * e))
    {w : ℝ} (hw : w ≤ chainWeight n m i) :
    (∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
      hs ((plaq U.toConfig μ ν x : Mat) - 1) ≤
        ρ.plainFactor P.β n j i w * ρ.ρ₀ i * (η / C.spacing i) ^ 2 ∧
      hs ((plaq W μ ν x : Mat) - 1) ≤
        ρ.plainFactor P.β n j i w * ρ.ρ₀ i * (η / C.spacing i) ^ 2) ∧
    IsFieldOfSizeOn C.toScales U.toConfig X {x} i (ρ.plainFactor P.β n j i w * ρ.ρ₁ i)
      (movedForm η δ A) ∧
    (F + H).IsOfSizeOn U.toConfig X {x} i P.βd
      (ρ.plainFactor P.β n j i w * ρ.ρ₀ i / ρ.CJ) := by
  have hc := (unitNorm_nonneg (C.spacing_pos m).le).trans hδ
  obtain ⟨p, f, s⟩ := EvaluationRadii.plain_excess_bounds P.β_pos.le P.β_lt_one.le hα hρ he hc hroom
  have hJ := zero_le_one.trans ρ.one_le_CJ
  have hn := ρ.nonnegUpTo_scaledBounds (j := n) P.β_lt_one.le m hm
  have hp' := EvaluationRadii.plain_layer_le P.β_pos.le hβ hL hi hj him
    (ρ.ρ₀_pos i).le (ρ.ρ₀_pos m).le (hg₀ i m) p hw
  have hf' := EvaluationRadii.plain_layer_le P.β_pos.le hβ hL hi hj him
    (ρ.ρ₁_pos i).le (ρ.ρ₁_pos m).le (hg₁ i m) f hw
  have hs' := EvaluationRadii.plain_layer_le (r := fun k ↦ ρ.ρ₀ k / ρ.CJ)
    P.β_pos.le hβ hL hi hj him (div_nonneg (ρ.ρ₀_pos i).le hJ) (div_nonneg (ρ.ρ₀_pos m).le hJ)
    (fun h ↦ (div_le_div_of_nonneg_right (hg₀ i m h) hJ).trans_eq (mul_div_assoc _ _ _)) s hw
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν hne hcell
    obtain ⟨hu, hv, h⟩ := hp μ ν hne hcell
    have k := (chain_plaq_scale (S := C.toScales) him (add_nonneg hn.1 hc)).trans
      (mul_le_mul_of_nonneg_right hp' (sq_nonneg _))
    rw [add_mul] at k
    refine ⟨hu.trans ((le_add_of_nonneg_right (by positivity)).trans k), ?_⟩
    exact (le_of_eq_of_le (congrArg hs (sub_add_sub_cancel _ _ _).symm)
      (hs_add_le _ _)).trans ((add_le_add h hv).trans ((add_comm _ _).trans_le k))
  · have hq := div_nonneg (C.spacing_pos i).le (C.spacing_pos m).le
    have ht := (unitNorm_le_div_mul (C.spacing_pos i).le (C.spacing_pos m)
      (C.spacing_monotone him)).trans (mul_le_mul_of_nonneg_left hδ hq)
    refine ((hf.of_scale_le him).chain_product U.isGField_toConfig hA hd ht).mono_const ?_
    rw [mul_add, mul_left_comm _ 2] at hf'
    exact hf'
  · rw [mul_div_assoc]
    refine ((hsz.add hH).of_scale_le_linear him (add_nonneg hn.2.1 hc) P.βd_pos.le).mono_const ?_
    simpa only [EvaluationRadii.scaledBounds, EvaluationRadii.scaledBy,
      LayerBounds.explicit_size_eq_mul_div] using hs'

namespace Label.AreSmallOld

variable {ℓ : Label C n} {O : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld O.toOperationParams 𝒳}
  {hL : 28 ≤ C.L}
  {Y : Finset (Site C.size)} {W₀ : Config N C.size} {B : Form1 N C.size}
  {q E : Site C.size → ℝ} {Ω : ℕ → Finset (Site C.size)}

local notation "𝒟" => chainNewSeq h𝒳 hL
local notation "𝕁" => current (C.spacing 0 : ℂ) P.setting.hG
local notation "inc" => SecondEntryForms.ofMove (C.spacing 0 : ℂ) P.setting.hG U.toConfig W₀ B

/-- **The pair of the plain chain**, Core `lem:chain-far`. Read the conclusions
of `prop:chain-excess` on X, with E at most three times the near source
(`plain_excess_le`). The configuration W is both the frame over W₀ and a
move of the argument V. Condition (E2) keeps the box radius θρ₀. -/
theorem plain_pair (hj : j ≤ n) (hβ : P.β ≤ 1 / 4) (hα : 1 ≤ Cα)
    (hg₀ : RadiusGrowth ρ.ρ₀) (hg₁ : RadiusGrowth ρ.ρ₁)
    (hρ : ∀ m ≤ n, ρ.ρ₀ m ≤ Cα * ρ.ρ₁ m)
    (hXY : X ⊆ Y) (hX : Disjoint X (ℓ.treatedRegion 𝒳))
    (hΩ : ∀ i ≤ j, Ω i ⊆ ℓ.toDomainSeq.Ω i) (h₀ : X ⊆ Ω 0)
    (hbox : HasLayerGauges C G P.Br Ω j X (ρ.scaledBounds P.β j).box U.toConfig)
    (hpu : HasLayerPlaquettes C (𝒟).Ω n Y (ρ.scaledBounds P.β n) U.toConfig)
    (hpv : HasLayerPlaquettes C (𝒟).Ω n Y (ρ.scaledBounds P.β n) V)
    (hV : EqOnBondsIn X V (expMul (η : ℂ) A U.toConfig))
    (hW : EqOnBondsIn X W (expMul (η : ℂ) δ V))
    (hJ : ∀ b ∈ bondsIn X, 𝕁 W b.1 b.2 ∈ G.lieC)
    (hmem : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC ∧ δ b.1 b.2 ∈ G.lieC)
    (hA : ∀ m ≤ n, IsFieldOfSizeOn C.toScales U.toConfig Y (layerOf (𝒟).Ω n Y m)
      m ((ρ.scaledBounds P.β n).form m) A)
    (hF : ∀ m ≤ n, F.IsOfSizeOn U.toConfig Y (layerOf (𝒟).Ω n Y m)
      m P.βd ((ρ.scaledBounds P.β n).size m))
    (hf : F.IsFormOf G (η : ℂ) U.toConfig X fun b ↦ 𝕁 W₀ b.1.1 b.1.2)
    (hframe : EqOnBondsIn X W (expMul (η : ℂ) B W₀))
    (hentry : IsChainEntry ℓ.toDomainSeq P.setting.hG U.toConfig W₀ B X P.βd q)
    (hsmall : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i,
      unitNorm U.toConfig A (C.spacing i) x ≤ 1 / 512 ∧
      unitNorm U.toConfig δ (C.spacing i) x ≤ 1 / 32)
    (hδ : ∀ x ∈ X, unitNorm U.toConfig δ ((𝒟).spacingAt x) x ≤ c * E x)
    (hp : ∀ x ∈ X, ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
      hs ((plaq W μ ν x : Mat) - (plaq V μ ν x : Mat)) ≤
        c * E x * (η / (𝒟).spacingAt x) ^ 2)
    (hq : ∀ x ∈ X, 5125 * N * q x ≤ c * E x)
    (he : ∀ x ∈ X, 0 ≤ E x)
    (hroom : ∀ x ∈ X, E x ≤ ρ.excessRoom P.β c d Cα * 2⁻¹ ^ (n - (𝒟).toDomSeq.sc x) *
      ρ.ρ₀ ((𝒟).toDomSeq.sc x) / 8) :
    IsLayerPairRep C G P.βd P.Br Ω j
      (LayerBounds.explicit ρ.ρ₀ ρ.ρ₁ ρ.CJ
        (fun i ↦ ρ.plainFactor P.β n j i (2⁻¹ ^ (n - i))) ρ.θ)
      (PairOn.ofConfig X W (𝕁 W)) (SupportField.restrict X U) (movedForm η δ A) (F + inc) := by
  have hu : EqOnBondsIn X ((SupportField.restrict X U).extend 1).toConfig U.toConfig :=
    fun _ hb ↦ (SupportField.restrict X U).toConfig_extend_of_mem hb
  have site (i) (hi : i ≤ j) (x) (hx : x ∈ layerOf Ω j X i) := by
    have hx' := layerOf_subset _ _ _ _ hx
    have hm := (𝒟).mem_layerOf_sc (n := n) (hXY hx') (by rw [chainNewSeq_Ω_succ]; simp)
    have heq := DomainSeq.sc_eq_of_mem_Ω_iff
      (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion (hL := hL) (disjoint_left.mp hX hx'))
    have him : i ≤ (𝒟).toDomSeq.sc x := by
      rw [heq]
      exact (ℓ.toDomainSeq.toDomSeq.mem_iff x i).mp (ℓ.toDomainSeq.mem_toDomSeq_Ω.mpr
        (hΩ i hi (mem_inter.mp (layerOf_subset_inter Ω X hi hx)).2))
    have hw : (2⁻¹ : ℝ) ^ (n - i) ≤ chainWeight n ((𝒟).toDomSeq.sc x) i := by
      unfold chainWeight
      split
      · rename_i h
        rw [h]
      · exact pow_le_one₀ (by norm_num) (by norm_num)
    have hinc := (hentry.isOfSizeOn hx').mono_const (hq x hx')
    rw [← heq] at hinc
    have ht := singleton_subset_iff.mpr hm.2
    have ha := (hA _ hm.1).mono_set ht
    exact plain_pair_at (W := W) (V := V) hβ (by omega) hi hj him hm.1
      hg₀ hg₁ hα (hρ _ hm.1) (he x hx') (hroom x hx') (hsmall i hi x hx).1
      (hsmall i hi x hx).2 (hδ x hx') (fun μ ν h b ↦
        ⟨hpu _ hm.1 x μ ν h (b.trans hXY) hm.2, hpv _ hm.1 x μ ν h (b.trans hXY) hm.2,
          hp x hx' μ ν h b⟩)
      ⟨fun b hb ↦ ha.A_le b (bondsIn_mono hXY hb),
        fun z hz μ ν h ↦ ha.grad_le z hz μ ν (h.trans hXY)⟩
      ((hF _ hm.1).mono hXY ht) hinc hw
  have small (b) (hb : b ∈ bondsIn X) :
      η * ‖A b.1 b.2‖ < 1 / 4 ∧ η * ‖δ b.1 b.2‖ < 1 / 4 := by
    obtain ⟨i, _, hi, hx⟩ := exists_mem_layerOf (Nat.zero_le j)
      (mem_bondsIn.mp hb).1 (h₀ (mem_bondsIn.mp hb).1)
    have h := hsmall i hi _ hx
    have sm {T : Form1 N C.size} (ht : unitNorm U.toConfig T (C.spacing i) b.2 ≤ 1 / 32) :
        η * ‖T b.1 b.2‖ < 1 / 4 :=
      (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le i)) (norm_nonneg _)).trans_lt
        (((mul_norm_le_unitNorm (C.spacing_pos i).le b.1).trans ht).trans_lt (by norm_num))
    exact ⟨sm (h.1.trans (by norm_num)), sm h.2⟩
  refine { eq := ?_
           forms := (hentry.isFormOf_add hframe hf).congr hu.symm
           J_mem := fun b ↦ hJ b.1 b.2
           form_mem := ?_
           box_class := fun m hm Q h ↦ HasGaugeOn.congr_of_subset hu.symm
             (fun _ hz ↦ hz.2) (hbox.box_class m hm Q h)
           box_top := fun Q h ho ↦ HasGaugeOn.congr_of_subset hu.symm
             (fun _ hz ↦ hz.2) (hbox.box_top Q h ho)
           size := fun i hi ↦ .of_forall_mem fun x hx ↦
             ⟨{x}, mem_singleton_self _, (site i hi x hx).2.2.congr hu.symm
               (hi.trans (hj.trans ℓ.ord_le))⟩
           form_le := fun i hi b hb hx ↦ (site i hi _ hx).2.1.A_le b hb (mem_singleton_self _)
           plaq_le := ?_, plaq_pair_le := ?_, grad_le := ?_ }
  · intro b
    change W _ _ = expMul (η : ℂ) (movedForm η δ A) U.toConfig _ _
    rw [hW b.1 b.2, expMul, hV b.1 b.2, expMul, expMul,
      expU_movedForm (small _ b.2).2 (small _ b.2).1, mul_assoc]
  · intro i hi x μ ν hn h hx
    rw [coe_plaqDev, plaq_congr_of_bondsIn hu h]
    exact ((site i hi x hx).1 μ ν hn h).1
  · intro i hi x μ ν hn h hx
    rw [plaq_congr_of_bondsIn (PairOn.toConfig_ofConfig W (𝕁 W)) h]
    exact ((site i hi x hx).1 μ ν hn h).2
  · intro b hb
    let L := G.lieCSubmodule P.setting.hG
    obtain ⟨ha, hd⟩ := small b hb
    exact L.smul_mem _ (psi_mem_lieC P.setting.hG (L.smul_mem _ (hmem b hb).2)
      (L.smul_mem _ (hmem b hb).1)
      (by rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le])
      (by rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le]))
  · intro i hi x hx μ ν h
    rw [Dfw_congr _ hu _ _ (layerOf_subset _ _ _ _ hx) (plaqCorners_subset_iff.mp h).2.1]
    exact (site i hi x hx).2.1.grad_le _ (mem_singleton_self _) μ ν h

end Label.AreSmallOld

end CoreLean.WilsonLoop
