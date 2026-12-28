module

public import CoreLean.WilsonLoop.Core.FinerBackground
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.SmoothPairSpace
public import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
public import CoreLean.WilsonLoop.Lattice.GaugeTransformCast

/-!
# A finer term at a smooth pair

## Main statements

* `IsSmoothPairRep.smoothQuint_num` bounds the numbers on the smaller set.
* `TrivTerm.finer_smooth_pair` gives the individual bound in the second family of
  Core `prop:lower-scale-chain`.

## Implementation notes

The quintuple lives first on the lattice of the smooth pair. We extend the forms
by zero away from their cells and transport them to the lattice of the term.
The second coordinate needs only (S1), so the exponent in (S2) is unrestricted.

## References

Core `def:smooth-pair`, `eq:trivial-coordinates`, `prop:finer-second-order`,
`prop:lower-scale-chain` ("The second family").
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

section Lattice

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Transport the five forms of Core `def:trivial-coordinates` along a lattice equality. -/
def Quint.cast (e : n = m) (P : Quint N n) : Quint N m := e ▸ P

omit [NeZero n] [NeZero m] in
@[simp] theorem Quint.cast_rfl (P : Quint N n) : P.cast rfl = P := rfl

omit [NeZero n] [NeZero m] in
theorem Quint.InLie.cast (e : n = m) {P : Quint N n} (h : P.InLie G) :
    (P.cast e).InLie G := by subst m; exact h

omit [NeZero n] [NeZero m] in
private theorem cast_A (e : n = m) (P : Quint N n) :
    (P.cast e).A = Form1.cast e P.A := by subst m; rfl

omit [NeZero n] [NeZero m] in
private theorem cast_B (e : n = m) (P : Quint N n) (μ : Fin 4) (x : Site n) :
    (P.cast e).B μ (x.cast e) = P.B μ x := by subst m; rfl

omit [NeZero n] [NeZero m] in
private theorem cast_K (e : n = m) (P : Quint N n) (μ ν : Fin 4) (x : Site n) :
    (P.cast e).K μ ν (x.cast e) = P.K μ ν x := by subst m; rfl

omit [NeZero n] [NeZero m] in
private theorem cast_ψ (e : n = m) (P : Quint N n) (x : Site n) :
    (P.cast e).ψ (x.cast e) = P.ψ x := by subst m; rfl

omit [NeZero n] [NeZero m] in
private theorem cast_p (e : n = m) (P : Quint N n) (μ : Fin 4) (x : Site n) :
    (P.cast e).p μ (x.cast e) = P.p μ x := by subst m; rfl

omit [NeZero n] in
private theorem cast_pair (e : n = m) (P : Quint N n) (a : ℂ) (hG : G.LieInput)
    (μ : Fin 4) (x : Site n) :
    (P.cast e).cfg a μ (x.cast e) = P.cfg a μ x ∧
    (P.cast e).second a hG μ (x.cast e) = P.second a hG μ x := by
  subst m
  exact ⟨rfl, rfl⟩

end Lattice

variable {R : Scales} {Q : Finset (Site R.size)} {j : ℕ} {β h t β' : ℝ}
  {q : WilsonLoop.PairOn N Q} {u : Site R.size → G.carrier}
  {A : Form1 N R.size} {F : SecondEntryForms N R.size}

/-- The coordinates in "The second family" of Core `prop:lower-scale-chain`.
The correction replaces the ordinary difference in (S3) by the covariant one. -/
def smoothQuint (Q : Finset (Site R.size)) (A : Form1 N R.size)
    (F : SecondEntryForms N R.size) : Quint N R.size where
  A := 0
  B μ x := if (μ, x) ∈ bondsIn Q then A μ x else 0
  K := (F.restrictK Q).K
  ψ x := if x ∈ Q then F.ψ x else 0
  p μ x := if (μ, x) ∈ innerBondsIn Q then F.p μ x -
    (D0 (R.spacing 0) (expMul (R.spacing 0) A 1) F.ψ μ x -
      D0 (R.spacing 0) 1 F.ψ μ x) else 0

namespace IsSmoothPairRep

/-- The zero extensions of the forms of Core `def:smooth-pair` and the corrected
remainder give a Lie-valued quintuple. -/
theorem smoothQuint_inLie (H : IsSmoothPairRep j β h t β' q u A F) (hG : G.LieInput) :
    (smoothQuint Q A F).InLie G := by
  have hz := (G.lieCSubmodule hG).zero_mem
  refine ⟨fun _ _ ↦ hz, fun μ x ↦ ?_, fun μ ν x ↦ ?_, fun x ↦ ?_, fun μ x ↦ ?_,
    H.isFormOf.restrictK_K_antisymm⟩
  · simp only [smoothQuint]
    split_ifs with hb
    · exact H.A_mem _ hb
    · exact hz
  · simp only [smoothQuint, SecondEntryForms.restrictK]
    split_ifs with hp
    · exact H.isFormOf.K_mem _ _ _ hp
    · exact hz
  · simp only [smoothQuint]
    split_ifs with hx
    · exact H.isFormOf.ψ_mem _ hx
    · exact hz
  · simp only [smoothQuint]
    split_ifs with hb
    · have hb' := innerBondsIn_subset_bondsIn Q hb
      have hy := H.isFormOf.ψ_mem _ (mem_bondsIn.1 hb').2
      refine (G.lieCSubmodule hG).sub_mem (H.isFormOf.p_mem _ hb) ?_
      simp only [D0, Dfw, expMul, Pi.one_apply, mul_one, Ad_one, ← smul_sub,
        sub_sub_sub_cancel_right]
      rw [mul_smul]
      exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
        (GaugeGroup.Ad_expU_mem hG ((G.lieCSubmodule hG).smul_mem _ (H.A_mem _ hb')) hy) hy)
    · exact hz

/-- The first entry of Core `eq:trivial-coordinates` for a smooth pair. -/
theorem smoothQuint_cfg (H : IsSmoothPairRep j β h t β' q u A F)
    {μ : Fin 4} {x : Site R.size} (hb : (μ, x) ∈ bondsIn Q) :
    (smoothQuint Q A F).cfg (R.spacing 0) μ x =
      q.toConfig.gauge (fun y ↦ u y) μ x := by
  rw [Quint.cfg, show (smoothQuint Q A F).A = 0 from rfl, expMul_zero_left,
    Quint.base, expMul, Pi.one_apply, Pi.one_apply, mul_one, Config.gauge]
  simp only [smoothQuint, ite_eq_left hb]
  rw [show q.toConfig μ x = q.U ⟨(μ, x), hb⟩ from q.toConfig_of_mem hb]
  exact (H.U_eq ⟨(μ, x), hb⟩).symm

/-- The covariant correction cancels in Core `eq:trivial-coordinates`. -/
theorem smoothQuint_second (H : IsSmoothPairRep j β h t β' q u A F) (hG : G.LieInput)
    {μ : Fin 4} {x : Site R.size} (hb : (μ, x) ∈ innerBondsIn Q) :
    (smoothQuint Q A F).second (R.spacing 0) hG μ x =
      Ad (u x) (q.interiorPart.toForm μ x) := by
  have hb' := innerBondsIn_subset_bondsIn Q hb
  have eq := H.isFormOf.restrictK.eq _ hb
  have he : Ad (u x) (q.interiorPart.toForm μ x) =
      (q.gauge fun y ↦ u y).J ⟨(μ, x), hb'⟩ := by
    rw [show q.interiorPart.toForm μ x = q.interiorPart.J ⟨(μ, x), hb'⟩ from
      q.interiorPart.toForm_of_mem hb', ← q.eqOnInterior_interiorPart.2 _ hb]
    rfl
  change _ = Ds2 (R.spacing 0) 1 (F.restrictK Q).K μ x +
    D0 (R.spacing 0) 1 F.ψ μ x + F.p μ x at eq
  rw [he, eq, Quint.second, Quint.cfg, show (smoothQuint Q A F).A = 0 from rfl,
    expMul_zero_left, add_sub_cancel_right]
  simp only [smoothQuint, ite_eq_left hb, Quint.base, D0, Dfw, expMul, ite_eq_left hb',
    ite_eq_left (mem_bondsIn.1 hb').1, ite_eq_left (mem_bondsIn.1 hb').2]
  change _ = _ + _ + F.p μ x
  abel

end IsSmoothPairRep

namespace IsSmoothPairRep

variable [NeZero N]

/-- The last coordinate in "The second family" of Core `prop:lower-scale-chain`.
In units of `a_j` the two contributions are bounded by `h³t` and `8(ht)(h²t)`. -/
theorem smoothQuint_p_le (H : IsSmoothPairRep j β h t β' q u A F)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hs : h * t ≤ 1 / 2048)
    {μ : Fin 4} {x : Site R.size} (hb : (μ, x) ∈ innerBondsIn Q) :
    R.spacing j ^ 3 * ‖(smoothQuint Q A F).p μ x‖ ≤ 3 * h ^ 2 * t := by
  have ha := R.spacing_pos j
  have hb' := innerBondsIn_subset_bondsIn Q hb
  have hA : R.spacing j * ‖A μ x‖ ≤ h * t := H.norm_A_le (μ, x) hb'
  have hψ : R.spacing j ^ 2 * ‖F.ψ (x + unit _ μ)‖ ≤ h ^ 2 * t :=
    H.norm_ψ_le _ (mem_bondsIn.1 hb').2
  have h₀ : R.spacing 0 * ‖A μ x‖ ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_right (R.spacing_monotone (Nat.zero_le j))
      (norm_nonneg _)).trans (hA.trans (hs.trans (by norm_num)))
  have hd : R.spacing j ^ 3 * ‖D0 (R.spacing 0) (expMul (R.spacing 0) A 1) F.ψ μ x -
      D0 (R.spacing 0) 1 F.ψ μ x‖ ≤ 8 * (h * t) * (h ^ 2 * t) := by
    rw [D0, D0, Dfw, Dfw, expMul, Dfw_moved _ (R.spacing_pos 0), add_sub_cancel_left,
      Pi.one_apply, Pi.one_apply, Ad_one]
    refine (mul_le_mul_of_nonneg_left (SpaceStability.efun_bound (R.spacing_pos 0) h₀ _)
      (by positivity)).trans ?_
    linarith only [mul_le_mul hA hψ (by positivity) ((by positivity :
      0 ≤ R.spacing j * ‖A μ x‖).trans hA)]
  have hp : R.spacing j ^ 3 * ‖F.p μ x‖ ≤ h ^ 2 * t :=
    (H.norm_p_le (μ, x) hb).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hh.1 hh.2 (show 2 ≤ 3 by norm_num)) ht)
  simp only [smoothQuint, ite_eq_left hb]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  have hn := mul_nonneg (sq_nonneg h) ht
  linarith only [hp, hd, hn, mul_le_mul_of_nonneg_right hs hn]

end IsSmoothPairRep

variable {C : CubeSystem} {Y Z : Finset (Site C.size)}
  {p : WilsonLoop.PairOn N Y} {v : Site C.size → G.carrier}
  {B : Form1 N C.size} {E : SecondEntryForms N C.size}

local notation "Fine" => Site (SequenceAverages.N0 C.seqDom)

private theorem in_cube {x : Site C.size} {μ : Fin 4} (hZ : Z ⊆ Y)
    (hx : x.cast C.size_eq_N0 ∈ bondsOf (fineSet C.seqDom (C.toTorus Z)) μ) :
    (μ, x) ∈ bondsIn Y :=
  bondsIn_mono hZ ((cast_mem_supportBondSet_of_eq (C.fineSet_toTorus Z)).1 hx)

private theorem on_cube {x : Site C.size} {μ ν : Fin 4} (hZ : Z ⊆ Y)
    (hx : PlaqIn (fineSet C.seqDom (C.toTorus Z)) μ ν (x.cast C.size_eq_N0)) :
    plaqCorners x μ ν ⊆ Y :=
  Finset.Subset.trans ((plaqIn_fineSet_cast_iff (C.fineSet_toTorus Z)).1 hx) hZ

private theorem inside_cube {x : Site C.size} {μ : Fin 4} (hZ : Z ⊆ Y)
    (hx : IsInteriorBond C.seqDom (fineSet C.seqDom (C.toTorus Z)) μ (x.cast C.size_eq_N0)) :
    (μ, x) ∈ innerBondsIn Y :=
  innerBondsIn_mono hZ ((isInteriorBond_fineSet_cast_iff (C.fineSet_toTorus Z)).1 hx)

private theorem fine_source (y : Fine) : ∃ x : Site C.size, x.cast C.size_eq_N0 = y :=
  ⟨y.cast C.size_eq_N0.symm, Site.cast_cast_symm _ y⟩

private theorem holder_coeff (hh : h ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hβ : 0 ≤ β) :
    2 * h ^ (2 + β) * t ≤ 3 * h ^ 2 * t := by
  rw [Real.rpow_add_of_nonneg hh.1 (by norm_num) hβ, Real.rpow_two]
  have he := Real.rpow_le_one hh.1 hh.2 hβ
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_of_le_one_right (sq_nonneg h) he]) ht


namespace IsSmoothPairRep

private theorem flat_second (H : IsSmoothPairRep j β h t β' p v B E)
    (hj : j ≤ C.k) (hZ : Z ⊆ Y) (hh : h ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hβ : 0 ≤ β) :
    Flat2 C.seqDom (C.toTorus Z) j β (3 * h ^ 2 * t) ((smoothQuint Y B E).cast C.size_eq_N0).K ∧
    Flat0 C.seqDom (C.toTorus Z) j β (3 * h ^ 2 * t) ((smoothQuint Y B E).cast C.size_eq_N0).ψ := by
  have hj₂ := sq_pos_of_pos (C.spacing_pos j)
  have he : sp C.seqDom.L C.seqDom.k j = C.spacing j := C.sp_eq_spacing _
  have h₂ : h ^ 2 * t ≤ 3 * h ^ 2 * t := by linarith [mul_nonneg (sq_nonneg h) ht]
  have hcoef (x y : Site C.size) := mul_le_mul_of_nonneg_right (holder_coeff hh ht hβ)
    (show 0 ≤ ((Blocks.d1 x y : ℝ) / C.L ^ j) ^ β by positivity)
  have sites (x : Fine) (hx : x ∈ fineSet C.seqDom (C.toTorus Z)) :
      ∃ y ∈ Y, y.cast C.size_eq_N0 = x := by
    rw [C.fineSet_toTorus] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hZ hy, rfl⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro μ ν y _ hy
    obtain ⟨x, rfl⟩ := fine_source y
    have hx := on_cube hZ hy
    rw [cast_K, he]
    simp only [smoothQuint, SecondEntryForms.restrictK_K_of_subset hx]
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((H.norm_K_add_norm_ψ_le x μ ν hx x (hx (mem_plaqCorners_self x μ ν))).trans h₂)
  · intro μ ν _ y y' hb _ hd
    obtain ⟨hy, hy'⟩ := WilsonLoop.plaqIn_of_box hj hb hd
    obtain ⟨x, rfl⟩ := fine_source y
    obtain ⟨x', rfl⟩ := fine_source y'
    have hx := on_cube hZ hy
    have hx' := on_cube hZ hy'
    rw [cast_K, cast_K, he, Blocks.d1_cast, div_mul_eq_mul_div, le_div_iff₀' hj₂]
    simp only [smoothQuint, SecondEntryForms.restrictK_K_of_subset hx,
      SecondEntryForms.restrictK_K_of_subset hx']
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((H.norm_K_sub_add_norm_ψ_sub_le x x' μ ν hx hx').trans (hcoef x x'))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := sites y hy
    rw [cast_ψ, he]
    simp only [smoothQuint, ite_eq_left hx]
    exact (H.norm_ψ_le x hx).trans h₂
  · intro y y' hb _ hd
    obtain ⟨hy, hy'⟩ := mem_of_box hj siteOffsets_nonempty (o := 0) (by simp [siteOffsets]) hb hd
    rw [cast_zero_offset] at hy hy'
    obtain ⟨x, hx, rfl⟩ := sites y hy
    obtain ⟨x', hx', rfl⟩ := sites y' hy'
    rw [cast_ψ, cast_ψ, he, Blocks.d1_cast, div_mul_eq_mul_div, le_div_iff₀' hj₂]
    simp only [smoothQuint, ite_eq_left hx, ite_eq_left hx']
    exact (H.norm_ψ_sub_le x hx x' hx').trans (hcoef x x')

end IsSmoothPairRep

variable [NeZero N]

/-- The bounds `s₁ = h t` and `s₂ = 3 h² t` in Core `prop:lower-scale-chain`.
The field `B` needs no Hölder estimate of its first differences. -/
theorem IsSmoothPairRep.smoothQuint_num (H : IsSmoothPairRep j β h t β' p v B E)
    (hj : j ≤ C.k) (hZ : Z ⊆ Y) (hh : h ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hβ : 0 ≤ β)
    (hs : h * t ≤ 1 / 2048) :
    ((smoothQuint Y B E).cast C.size_eq_N0).Num (C.toTorus Z) j β (h * t) (3 * h ^ 2 * t) := by
  have he : sp C.seqDom.L C.seqDom.k j = C.spacing j := C.sp_eq_spacing _
  have ha : aC C.seqDom = (C.spacing 0 : ℂ) := congrArg Complex.ofReal C.eta_eq_spacing_zero
  have h₂ : h ^ 2 * t ≤ 3 * h ^ 2 * t := by linarith [mul_nonneg (sq_nonneg h) ht]
  have h₀ : ((smoothQuint Y B E).cast C.size_eq_N0).A = 0 := by
    rw [cast_A]
    funext μ y
    obtain ⟨x, rfl⟩ := fine_source y
    rw [Form1.cast_apply_cast]
    rfl
  obtain ⟨hK, hψ⟩ := H.flat_second hj hZ hh ht hβ
  refine ⟨?_, ?_, ?_, ?_, ?_, hK, hψ, ?_⟩
  · intro μ x _
    simpa [h₀] using mul_nonneg hh.1 ht
  · intro μ ν x _
    simp only [h₀, dF, Pi.zero_apply, sub_zero, smul_zero, norm_zero, mul_zero]
    positivity
  · intro μ ν x y _ _ _
    simp only [h₀, dF, Pi.zero_apply, sub_zero, smul_zero, norm_zero]
    positivity
  · intro μ y hy
    obtain ⟨x, rfl⟩ := fine_source y
    have hx := in_cube hZ hy
    rw [he, cast_B]
    simp only [smoothQuint, ite_eq_left hx]
    exact H.norm_A_le (μ, x) hx
  · intro μ ν y hy
    obtain ⟨x, rfl⟩ := fine_source y
    have hx := on_cube hZ hy
    have hb : (ν, x) ∈ bondsIn Y := mem_bondsIn.2
      ⟨hx (mem_plaqCorners_self _ _ _), hx (by simp [plaqCorners])⟩
    have hb' : (ν, x + unit _ μ) ∈ bondsIn Y := mem_bondsIn.2
      ⟨hx (by simp [plaqCorners]), hx (by simp [plaqCorners])⟩
    rw [he, dF, ha, ← Site.cast_add_unit, cast_B, cast_B]
    simp only [smoothQuint, ite_eq_left hb, ite_eq_left hb']
    simpa only [Dfw, Pi.one_apply, Ad_one] using (H.norm_grad_le x μ ν hx).trans h₂
  · intro μ y hy
    obtain ⟨x, rfl⟩ := fine_source y
    rw [he, cast_p]
    exact H.smoothQuint_p_le hh ht hs (inside_cube hZ hy)

/-- Torus representative of the argument of `f` in Core `prop:lower-scale-chain`.
The second entry is only read at interior bonds of the cube. -/
def PairOn.finerPair (C : CubeSystem) {Y : Finset (Site C.size)} (p : WilsonLoop.PairOn N Y) :
    Config N (SequenceAverages.N0 C.seqDom) × Form1 N (SequenceAverages.N0 C.seqDom) :=
  (p.toConfig.cast C.size_eq_N0, Form1.cast C.size_eq_N0 p.interiorPart.toForm)

omit [NeZero N] in
/-- The pair of the transported quintuple on `Z` is the transform by `v` of the
original pair, as in "The second family" of Core `prop:lower-scale-chain`. -/
theorem IsSmoothPairRep.smoothQuint_pair (H : IsSmoothPairRep j β h t β' p v B E)
    (hG : G.LieInput) (hZ : Z ⊆ Y) :
    (∀ μ, ∀ x ∈ bondsOf (fineSet C.seqDom (C.toTorus Z)) μ,
      ((smoothQuint Y B E).cast C.size_eq_N0).cfg (aC C.seqDom) μ x =
        (p.finerPair C).1.gauge (Site.castGauge C.size_eq_N0 v) μ x) ∧
    ∀ μ x, IsInteriorBond C.seqDom (fineSet C.seqDom (C.toTorus Z)) μ x →
      ((smoothQuint Y B E).cast C.size_eq_N0).second (aC C.seqDom) hG μ x =
        Ad (Site.castGauge C.size_eq_N0 v x) ((p.finerPair C).2 μ x) := by
  have ha : aC C.seqDom = (C.spacing 0 : ℂ) := congrArg Complex.ofReal C.eta_eq_spacing_zero
  constructor
  · intro μ y hy
    obtain ⟨x, rfl⟩ := fine_source y
    rw [ha, (cast_pair _ _ _ hG μ x).1, H.smoothQuint_cfg (in_cube hZ hy)]
    simp only [PairOn.finerPair, Config.gauge, ← Site.cast_add_unit, Site.castGauge_cast,
      Config.cast_apply_cast]
  · intro μ y hy
    obtain ⟨x, rfl⟩ := fine_source y
    rw [ha, (cast_pair _ _ _ hG μ x).2, H.smoothQuint_second hG (inside_cube hZ hy)]
    simp only [PairOn.finerPair, Site.castGauge_cast, Form1.cast_apply_cast]

/-- The fixed gauge and the uniform smooth representations on the family used in
Core `prop:lower-scale-chain`, "The second family". -/
structure SmoothTermFamily (C : CubeSystem) (G : GaugeGroup N) (Y : Finset (Site C.size))
    (j : ℕ) (β h t β' : ℝ) (ι : Type*) [Fintype ι] where
  Ω : Set (ι → ℂ)
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  conj : ∀ z ∈ Ω, star z ∈ Ω
  u : Site C.size → G.carrier
  pair : (ι → ℂ) → WilsonLoop.PairOn N Y
  A : (ι → ℂ) → Form1 N C.size
  F : (ι → ℂ) → SecondEntryForms N C.size
  rep : ∀ z ∈ Ω, IsSmoothPairRep j β h t β' (pair z) u (A z) (F z)

variable {ι : Type*} [Fintype ι]

/-- The explicit coordinates of the smooth family for Core `prop:finer-second-order`. -/
def SmoothTermFamily.coords (M : SmoothTermFamily C G Y j β h t β' ι) (z : ι → ℂ) :=
  (smoothQuint Y (M.A z) (M.F z)).cast C.size_eq_N0

/-- **Core `prop:lower-scale-chain`, "The second family".** On a cube containing `Z`
assume the representations of `def:smooth-pair` at the ratio `h = a_j / a_i`.
The two smallness hypotheses are exactly those of `prop:finer-second-order` with
`s₁ = h t` and `s₂ = 3 h² t`. -/
theorem TrivTerm.finer_smooth_pair (hsimple : G.IsSimple) {i : ℕ} (hji : j < i) (hi : i ≤ C.k)
    (he : h = C.spacing j / C.spacing i) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hZ : Z ⊆ Y)
    {δ : ℝ} {x₀ : Fine} {crd : Fine → Fin 4 → ℤ}
    (hg : BoxGeom C.seqDom (C.toTorus Z) j δ x₀ crd)
    {w : QWeights} {CJ ρ₂ : ℝ} (hw : w.Le N (finerWeight N C.L CJ ρ₂))
    (hs : δ * (h * t) ≤ 1 / 2048)
    (hσ : finerWeight N C.L CJ ρ₂ * δ * (3 * h ^ 2 * t + (h * t) ^ 2) ≤ 1 / 4)
    {𝔇 : Set (Config N (SequenceAverages.N0 C.seqDom) × Form1 N (SequenceAverages.N0 C.seqDom))}
    {f : Config N (SequenceAverages.N0 C.seqDom) × Form1 N (SequenceAverages.N0 C.seqDom) → ℂ}
    {ϱ : ℝ}
    (hf : TrivTerm (S := C.seqDom) hG (C.toTorus Z) j β w 𝔇 f ϱ)
    (M : SmoothTermFamily C G Y j β h t β' ι)
    (ha : ∀ z ∈ M.Ω, AnQuint M.coords z)
    (hr : ∀ z ∈ M.Ω, star z = z → ∀ ν, (M.coords z).B ν x₀ ∈ G.lie)
    (hfa : AnalyticOnNhd ℂ (fun z ↦ f ((M.pair z).finerPair C)) M.Ω)
    (hfr : ∀ z ∈ M.Ω, star z = z →
      (M.pair z).finerPair C ∈ 𝔇 ∧ IsRealPair G ((M.pair z).finerPair C))
    {z : ι → ℂ} (hz : z ∈ M.Ω) :
    ‖f ((M.pair z).finerPair C) - f (1, 0)‖ ≤
      32 * ϱ * (finerWeight N C.L CJ ρ₂ * δ * 4 * h ^ 2 * t) ^ 2 := by
  have hj := hji.le.trans hi
  have hp : 0 < h := he.symm ▸ div_pos (C.spacing_pos j) (C.spacing_pos i)
  have h3 : 3 * h ≤ 1 := by
    rw [he, ← mul_div_assoc, div_le_iff₀ (C.spacing_pos i), one_mul]
    refine le_trans ?_ (C.spacing_monotone (show j + 1 ≤ i from hji))
    rw [C.spacing_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.three_le_L) (C.spacing_pos j).le
  have hh : h ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le, by linarith⟩
  have ht₀ := ht.1
  have hd : 0 < δ := zero_lt_one.trans_le hg.one_le
  have hΛ := hw.pos
  have hsize : FinerSize δ (h * t) (3 * h ^ 2 * t) :=
    ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_right h3 (mul_pos hp ht₀).le], hs⟩
  have hw' := hw.small (M := δ * (3 * h ^ 2 * t + (h * t) ^ 2))
    (by positivity) (mul_assoc _ _ _).symm.le (by positivity) hσ
  have hb := hf.family_norm_sub_le_of_size hsimple hj hβ hβ₁ hg hsize hw'
    M.isOpen M.convex M.conj (Q := M.coords) ha
    (fun y hy ↦ ((M.rep y hy).smoothQuint_inLie hG).cast _)
    (fun y hy ↦ (M.rep y hy).smoothQuint_num hj hZ hh ht₀.le hβ (hsize.bounds hg.one_le).2.1)
    (fun y hy hr' ν ↦ ⟨by
      obtain ⟨x, rfl⟩ := fine_source x₀
      rw [SmoothTermFamily.coords, cast_A, Form1.cast_apply_cast]
      exact G.zero_mem_lie, hr y hy hr' ν⟩)
    (q := fun y ↦ (M.pair y).finerPair C) hfa hfr (Site.castGauge_mem C.size_eq_N0 M.u)
    (fun y hy _ ↦ ((M.rep y hy).smoothQuint_pair hG hZ).1)
    (fun y hy _ ↦ ((M.rep y hy).smoothQuint_pair hG hZ).2) hz
  have hρ := hf.bound_nonneg
  refine hb.trans (mul_le_mul (by linarith only [hρ]) (pow_le_pow_left₀ (by positivity) ?_ 2)
    (sq_nonneg _) (by positivity))
  rw [show finerWeight N C.L CJ ρ₂ * δ * 4 * h ^ 2 * t =
    finerWeight N C.L CJ ρ₂ * δ * (4 * h ^ 2 * t) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_of_le_one ht₀.le ht.2 (by norm_num : 2 ≠ 0))
    (sq_nonneg h)]

end CoreLean.WilsonLoop

end
