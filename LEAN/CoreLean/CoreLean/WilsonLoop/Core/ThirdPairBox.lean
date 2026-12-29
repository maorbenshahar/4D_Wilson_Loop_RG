module

public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.ThirdPairInput
public import CoreLean.WilsonLoop.Core.ThirdPairInside
public import CoreLean.WilsonLoop.Core.TreatedCoupling

/-!
# The third configuration on the sets `W_h^{∼3}` of a label

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-inside`: the sets `Y_h = W_h^{∼3}` and
`Y_h^-` of the treated components in a domain, the layers of the sequence of the label there, and
the conclusions of the proposition as one structure, which `prop:third-pair`(v), (vi) reads.

## Main definitions

* `Label.thirdBox`, `Label.thirdBoxInner`: the sites of `Y_h` and `Y_h^-` in `W⁺`.
* `Label.IsThirdPairInside`: the conclusions of `prop:third-inside`, `eq:third-inside` and
  `eq:third-inside-bounds`.
* `Label.HasThirdPlaquettes`: the plaquettes of a gauge field on `Y_h^-` in the domains of the label
  (the class `𝔘_{Y_h}(α)` of `eq:regular-fields` there).

## Main statements

* `Label.AreSmallOld.mem_thirdBox_of_dinf_le`, `Label.AreSmallOld.mem_thirdBoxInner`: the sites near
  `𝒲₂` lie in the geometric box, and the supported sites close enough lie in `Y_h^- ∩ W⁺`.
* `Label.AreSmallOld.sc_label_le_oldOrder`: the layers of the label in `Y_h` have `j ≤ h`.
* `Label.sc_le_sc_add_one`, `oldLayerDecay_mul_inv_spacing_pow_le`: the layers of two neighbouring
  sites differ by one at most, and the bounds `λ_j a_j^{-k}` by a factor `L^16`.
* `Label.HasThirdPlaquettes.hs_plaq_le`: the plaquettes next to a site, in the unit of its layer.

## Implementation notes

* **The layers.**  The Core speaks of the layers `j ≤ h` of the old sequence and of the sequence of
  the label.  The two agree in the domains `i ≤ h`, and `Y_h` does not meet `Ω_{h+1}`, so the layer
  of a site of `Y_h` is that of the sequence of the label.
* **One number.**  The right sides of the three lines of `eq:third-inside-bounds` are three numbers;
  the structure has one number `e` for all of them, with the factor `λ_j` in the first two lines.
* **The bounds near a site.**  The proposition bounds the fields at each site in its unit, with the
  modulus of the first differences.  `IsUnitBoundAt` has these two bounds, the first in the ball of
  the radius of the unit, where it follows from the bounds at the centre with a factor `5`
  (`LocalisedSetting.isUnitBoundAt_of_unitHolder_le`).
* **Functions on the torus.**  The real fields and gauge transformations are functions on the whole
  torus with values in `𝔤` and `G`: continue them by `0` and `1`.  The relations and the bounds are
  asked on `Y_h ∩ W⁺` by the convention after `def:successive-sequences`.
* **The third relation** is asked on the bonds with both ends in `W_h^{∼3} ∖ W_h^{∼1}`; the Core has
  the closure of this set.

## References

* Core, `prop:third-inside`, `eq:third-inside`, `eq:third-inside-bounds`, `prop:third-pair`(v).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bounds `λ_j a_j^{-k}` of two neighbouring layers** differ by a factor of at most `L^16`,
for `k ≤ 16`. -/
theorem oldLayerDecay_mul_inv_spacing_pow_le (S : Scales) (h : ℕ) {i j k : ℕ} (hk : k ≤ 16)
    (hij : i ≤ j + 1) (hji : j ≤ i + 1) :
    oldLayerDecay S.L h i * (S.spacing i)⁻¹ ^ k ≤
      (S.L : ℝ) ^ 16 * (oldLayerDecay S.L h j * (S.spacing j)⁻¹ ^ k) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hi := S.spacing_pos i
  have hj := S.spacing_pos j
  have hd := oldLayerDecay_nonneg S.L h j
  have step (d : ℕ) (hd' : 16 * (h - j - 2) ≤ d + 16 * (h - i - 2)) :
      oldLayerDecay S.L h i ≤ (S.L : ℝ) ^ d * oldLayerDecay S.L h j := by
    rw [oldLayerDecay, oldLayerDecay, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀
      (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ hL hd'
  rcases Nat.lt_or_ge i j with hlt | hge
  · obtain rfl : j = i + 1 := by omega
    have h₁ : (S.spacing i)⁻¹ ^ k = (S.L : ℝ) ^ k * (S.spacing (i + 1))⁻¹ ^ k := by
      rw [S.spacing_succ, ← mul_pow]
      congr 1
      field_simp
    have h₂ := step 0 (by omega)
    rw [pow_zero, one_mul] at h₂
    rw [h₁]
    calc _ ≤ oldLayerDecay S.L h (i + 1) * ((S.L : ℝ) ^ 16 * (S.spacing (i + 1))⁻¹ ^ k) := by gcongr
      _ = _ := by ring
  · have h₂ := step 16 (by omega)
    have h₁ : (S.spacing i)⁻¹ ^ k ≤ (S.spacing j)⁻¹ ^ k := by
      gcongr
      exact S.spacing_monotone hge
    calc _ ≤ (S.L : ℝ) ^ 16 * oldLayerDecay S.L h j * (S.spacing j)⁻¹ ^ k := by gcongr
      _ = _ := by ring

/-- **The bounds `λ_j a_j^{-k}` in the unit `a_h`**, for `j ≤ h` and `k ≤ 16`:
`a_h^k λ_j ≤ L^{2k} a_j^k`. -/
theorem spacing_pow_mul_oldLayerDecay_le_pow (S : Scales) {j h k : ℕ} (hk : k ≤ 16) (hj : j ≤ h) :
    S.spacing h ^ k * oldLayerDecay S.L h j ≤ (S.L : ℝ) ^ (2 * k) * S.spacing j ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hs : S.spacing (j + d) = (S.L : ℝ) ^ d * S.spacing j := by
    have := S.spacing_div_spacing (j + d) j
    rw [div_eq_iff (S.spacing_pos j).ne'] at this
    simpa using this
  have hj' := S.spacing_pos j
  have key : (S.L : ℝ) ^ (d * k) * ((S.L : ℝ) ^ (16 * (j + d - j - 2)))⁻¹ ≤
      (S.L : ℝ) ^ (2 * k) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
    refine pow_le_pow_right₀ hL ?_
    obtain hd | ⟨c, rfl⟩ := (lt_or_ge d 2).imp_right Nat.exists_eq_add_of_le
    · exact (Nat.mul_le_mul_right k hd.le).trans (Nat.le_add_right _ _)
    · rw [show j + (2 + c) - j - 2 = c by omega, add_mul, mul_comm c k]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right c hk) _
  calc _ = (S.L : ℝ) ^ (d * k) * ((S.L : ℝ) ^ (16 * (j + d - j - 2)))⁻¹ * S.spacing j ^ k := by
        rw [hs, mul_pow, ← pow_mul, oldLayerDecay]; ring
    _ ≤ _ := by gcongr

/-- `λ_j ≤ 1`. -/
theorem oldLayerDecay_le_one (S : Scales) (h j : ℕ) : oldLayerDecay S.L h j ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.L_pos))

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {G : GaugeGroup N}

namespace Label

variable (ℓ P 𝒳 Y) in
/-- **The set `Y_h = W_h^{∼3}`** (Core, `prop:third-inside`) of the treated components in the domain
`Y`. -/
def thirdBoxRegion : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites Y ∩ ℓ.chainNbhd P.toOperationParams 𝒳 3

variable (ℓ P 𝒳 Y) in
/-- The support of the configuration on `Y_h` (Core, convention after
`def:successive-sequences`).

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the configuration on `Y_h ∩ W⁺` and its bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
def thirdBox : Finset (Site C.size) :=
  ℓ.thirdBoxRegion P 𝒳 Y ∩ ℓ.supportPlus

variable (ℓ P 𝒳 Y) in
/-- **The sites of `Y_h^- ∩ W⁺`** (Core, `prop:third-inside`). The distance `σ/8` is measured
from the complement of the geometric region `Y_h`, with `σ = M R_{h+1} a_{h+1}`.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
def thirdBoxInner : Finset (Site C.size) :=
  {x ∈ ℓ.thirdBox P 𝒳 Y | ∀ z ∉ ℓ.thirdBoxRegion P 𝒳 Y,
    chainWidth C n P.toOperationParams ≤ 8 * dinf x z}

/-! ### The sites near `𝒲₂` -/

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
include h𝒳 hY

/-- **The sites near `𝒲₂` lie in `Y_h`**: those within `σ` of `𝒲₂` along a way through a site of the
domain. -/
theorem mem_thirdBox_of_dinf_le {k : ℕ} {x z : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) k)
    (hz : k + dinf x z ≤ chainWidth C n P.toOperationParams) :
    z ∈ ℓ.thirdBoxRegion P 𝒳 Y := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
  obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
  have hlt := (h𝒳 X hX).oldOrder_lt
  have key (y) (hy : dinf w y ≤ chainWidth C n P.toOperationParams) :
      y ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
    by_contra h
    have := distGE_oldNbhd (ℓ := ℓ) (X := X) hlt 2 1 w hwX y (mem_compl.2 h)
    rw [one_mul] at this
    change chainWidth C n P.toOperationParams ≤ _ at this
    have := L_le_chainWidth C n P.toOperationParams
    have := C.L_pos
    omega
  have hsub := (h𝒳 X hX).oldNbhd_subset_unionSites le_rfl hlt (k := 3) (by norm_num)
  have hXY : X ⊆ Y := hY.subset_of_mem_unionSites hX
    (hsub (key x (by rw [dinf_comm]; omega))) hx
  have hzX := key z ((dinf_triangle w x z).trans (by rw [dinf_comm w x]; omega))
  exact mem_inter.2 ⟨unionSites_mono hXY (hsub hzX), mem_chainNbhd.2 ⟨X, hX, hzX⟩⟩

omit hY in
/-- Outside `𝒲₁` the third box already lies in the support of the label. -/
theorem mem_supportPlus_of_mem_thirdBoxRegion {x : Site C.size}
    (hx : x ∈ ℓ.thirdBoxRegion P 𝒳 Y) (hn : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 1) :
    x ∈ ℓ.supportPlus := by
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 (mem_inter.1 hx).2
  exact ℓ.componentSupport_subset_supportPlus X
    ((h𝒳 X hX).mem_componentSupport_of_notMem_oldNbhd
      ((h𝒳 X hX).oldNbhd_subset_unionSites le_rfl (h𝒳 X hX).oldOrder_lt (by norm_num) hxX)
      (k := 1) fun h ↦ hn (mem_chainNbhd.2 ⟨X, hX, h⟩))

/-- Within `σ/2` of `𝒲₂`, support only needs to be checked in `𝒲₁` to obtain `Y_h^- ∩ W⁺`.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem mem_thirdBoxInner {k : ℕ} {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) k)
    (hs : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 1 → x ∈ ℓ.supportPlus)
    (hk : 2 * k ≤ chainWidth C n P.toOperationParams) : x ∈ ℓ.thirdBoxInner P 𝒳 Y := by
  have hx₃ := h𝒳.mem_thirdBox_of_dinf_le hY hx hx' (z := x) (by simp; omega)
  have hxP := (em (x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 1)).elim hs
    (h𝒳.mem_supportPlus_of_mem_thirdBoxRegion hx₃)
  refine mem_filter.2 ⟨mem_inter.2 ⟨hx₃, hxP⟩, fun z hz ↦ ?_⟩
  by_contra h
  exact hz (h𝒳.mem_thirdBox_of_dinf_le hY hx hx' (by omega))

omit hY in
/-- **The layers of the label in `Y_h` have `j ≤ h`** (Core, `prop:third-inside`), as `W_h^{∼8}`
does not meet `Ω_{h+1}`. -/
theorem sc_label_le_oldOrder_of_mem_region {x : Site C.size} (hx : x ∈ ℓ.thirdBoxRegion P 𝒳 Y) :
    ℓ.toDomainSeq.toDomSeq.sc x ≤ P.oldOrder n := by
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 (mem_inter.1 hx).2
  have hΩ : x ∉ ℓ.Ω (P.oldOrder n + 1) := by
    have h : x ∈ ℓ.oldNbhd X (P.oldOrder n) 8 := oldNbhd_mono (by norm_num) hxX
    rw [← (h𝒳 X hX).sdiff_Ω _ le_rfl (h𝒳 X hX).oldOrder_lt] at h
    exact (mem_sdiff.1 h).2
  by_contra h
  exact hΩ ((ℓ.toDomainSeq.toDomSeq.mem_iff x _).2 (not_le.1 h))

omit hY in
/-- The scale bound on the supported box follows from the geometric bound.
The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem sc_label_le_oldOrder {x : Site C.size} (hx : x ∈ ℓ.thirdBox P 𝒳 Y) :
    ℓ.toDomainSeq.toDomSeq.sc x ≤ P.oldOrder n :=
  h𝒳.sc_label_le_oldOrder_of_mem_region (mem_inter.1 hx).1

end AreSmallOld

/-! ### The layers of neighbouring sites -/

/-- **The layers of two sites within the unit of one of them differ by one at most** (Core,
`eq:separation`). -/
theorem sc_le_sc_add_one (ℓ : Label C n) {x z : Site C.size}
    (hz : dinf x z ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
    ℓ.toDomainSeq.toDomSeq.sc z ≤ ℓ.toDomainSeq.toDomSeq.sc x + 1 := by
  refine DomSeq.sc_le_succ_of_dinf_le _ (by rw [DomainSeq.toDomSeq_RM]; positivity) ?_
  have hM : (1 : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by norm_num) (pow_pos C.L_pos _).ne')
  rw [DomainSeq.toDomSeq_RM]
  exact (by exact_mod_cast hz : (dinf x z : ℝ) ≤ (C.L : ℝ) ^ ℓ.toDomainSeq.toDomSeq.sc x).trans
    (le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg _) _) hM)

variable (ℓ P 𝒳 Y) in
/-- **The plaquettes of a gauge field on `Y_h^- ∩ W⁺` in the domains of the label**: at most
`α (a₀/a_i)²` if the corners lie in `Ω_i` (Core, the class `𝔘_{Y_h}(α)`, in which the configuration
`U_{h,1/2}` lies with `α = B₃a_⋆`).

The Core names all of `Y_h^-`. Following the convention after `def:successive-sequences`,
we require the plaquette corners to lie in `Y_h^- ∩ W⁺` (MathePhysics#87). -/
def HasThirdPlaquettes (α : ℝ) (U : Config N C.size) : Prop :=
  ∀ i y μ ν, plaqCorners y μ ν ⊆ ℓ.thirdBoxInner P 𝒳 Y ∩ ℓ.Ω i →
    hs (((plaq U μ ν y : GLN) : Mat) - 1) ≤ α * (C.spacing 0 / C.spacing i) ^ 2

/-- **The plaquettes next to a site, in the unit of its layer**: if the corners lie in
`Y_h^- ∩ W⁺` within the distance one of `x`, they lie in the domain before that of `x`.

The Core names all of `Y_h^-`. Following the convention after `def:successive-sequences`,
we require the plaquette corners to lie in `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem HasThirdPlaquettes.hs_plaq_le {α : ℝ} {U : Config N C.size}
    (hU : ℓ.HasThirdPlaquettes P 𝒳 Y α U) (hα : 0 ≤ α) {x y : Site C.size} {μ ν : Fin 4}
    (hy : plaqCorners y μ ν ⊆ ℓ.thirdBoxInner P 𝒳 Y) (hx : ∀ z ∈ plaqCorners y μ ν, dinf x z ≤ 1) :
    hs (((plaq U μ ν y : GLN) : Mat) - 1) ≤
      (C.L : ℝ) ^ 2 * α * (C.spacing 0 / C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) ^ 2 := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hsc (z) (hz : z ∈ plaqCorners y μ ν) :
      z ∈ ℓ.Ω (ℓ.toDomainSeq.toDomSeq.sc x - 1) := by
    refine (ℓ.toDomainSeq.toDomSeq.mem_iff z _).2 ?_
    have := ℓ.sc_le_sc_add_one (x := z) (z := x) (by
      rw [dinf_comm]
      exact (hx z hz).trans (Nat.one_le_pow _ _ C.L_pos))
    omega
  refine (hU _ y μ ν fun z hz ↦ mem_inter.2 ⟨hy hz, hsc z hz⟩).trans ?_
  set i := ℓ.toDomainSeq.toDomSeq.sc x
  have h₀ := C.spacing_pos 0
  have hi := C.spacing_pos i
  have hi' := C.spacing_pos (i - 1)
  have h₁ : C.spacing i ≤ C.L * C.spacing (i - 1) := by
    rw [← C.spacing_succ]
    exact C.spacing_monotone (by omega)
  calc _ ≤ α * (C.L * (C.spacing 0 / C.spacing i)) ^ 2 := by
        gcongr
        rw [mul_div_assoc', div_le_div_iff₀ hi' hi]
        nlinarith
    _ = _ := by ring

/-! ### The conclusions of `prop:third-inside` -/

variable (ℓ P 𝒳 Y) in
/-- **The conclusions of `prop:third-inside`** (Core, `eq:third-inside`, `eq:third-inside-bounds`),
for the components in the domain `Y`, with one number `e` for the right sides of the bounds, which
are multiplied by `λ_j` in the layer `j` of the label: the configuration `c₁ʳ` is `cr`, the fields
`ℋ'` and `ℋ''` are `H₁` and `H₂`, and `ℋ'''`, `w'`, `w''`, `w'''`, `U_{h,1/2}` are those of the data
`D`.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the move identities on `Y_h ∩ W⁺` and the form bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
structure IsThirdPairInside (G : GaugeGroup N) (β e : ℝ) (cr : Config N C.size)
    (H₁ H₂ : Form1 N C.size) (D : ThirdPairData N C.toScales) : Prop where
  /-- `c₁ = (e^{ia₀ℋ'}c₁ʳ)^{w'}` on the bonds of `Y_h ∩ W⁺`. -/
  third_eq : EqOnBondsIn (ℓ.thirdBox P 𝒳 Y) D.third
    ((expMul (C.spacing 0 : ℂ) H₁ cr).gauge D.innerGauge)
  /-- `c₁ʳ = (e^{ia₀ℋ''}U_{h,1/2})^{w''}` on the bonds of `Y_h ∩ W⁺`. -/
  real_eq : EqOnBondsIn (ℓ.thirdBox P 𝒳 Y) cr
    ((expMul (C.spacing 0 : ℂ) H₂ D.half).gauge D.realGauge)
  /-- `U_{h,1/2} = (e^{ia₀ℋ'''})^{w'''}` on the bonds of `Y_a ∩ W⁺`. -/
  half_eq : EqOnBondsIn (ℓ.thirdBox P 𝒳 Y \ ℓ.chainNbhd P.toOperationParams 𝒳 1) D.half
    ((expMul (C.spacing 0 : ℂ) D.surfaceForm 1).gauge D.surfaceGauge)
  /-- On a bond of the geometric box leaving `W⁺`, all three configurations keep the same
  datum of layer zero (Core, `prop:third-inside`, convention after `def:successive-sequences`,
  MathePhysics#87). -/
  off_support : ∀ b ∈ bondsIn (ℓ.thirdBoxRegion P 𝒳 Y), b ∉ bondsIn ℓ.supportPlus →
    D.third b.1 b.2 = cr b.1 b.2 ∧ cr b.1 b.2 = D.half b.1 b.2
  /-- The first two forms vanish on layer-zero bonds of the geometric box, including
  the supported side of the boundary of `W⁺` (Core, `prop:third-inside`, MathePhysics#87). -/
  forms_zero : ∀ b ∈ bondsIn (ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1),
    H₁ b.1 b.2 = 0 ∧ H₂ b.1 b.2 = 0
  /-- The gauges fix the sites of layer zero on either side of the boundary of `W⁺`
  (Core, `prop:third-inside`, MathePhysics#87). -/
  gauges_one : ∀ x ∈ ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1, D.innerGauge x = 1 ∧ D.realGauge x = 1
  /-- `ℋ'` has its values in `𝔤^c`. -/
  inner_mem : ∀ b ∈ bondsIn (ℓ.thirdBox P 𝒳 Y), H₁ b.1 b.2 ∈ G.lieC
  /-- `ℋ''` has its values in `𝔤`. -/
  real_mem : ∀ μ x, H₂ μ x ∈ G.lie
  /-- `ℋ'''` has its values in `𝔤`. -/
  surface_mem : ∀ μ x, D.surfaceForm μ x ∈ G.lie
  /-- `w'` is a complex gauge transformation. -/
  innerGauge_mem : ∀ x ∈ ℓ.thirdBox P 𝒳 Y, D.innerGauge x ∈ G.complexified
  realGauge_mem : ∀ x, D.realGauge x ∈ G.carrier
  surfaceGauge_mem : ∀ x, D.surfaceGauge x ∈ G.carrier
  /-- The first line of `eq:third-inside-bounds`: `ℋ'` and its first differences, with the modulus.
  -/
  inner_le : ∀ x ∈ ℓ.thirdBoxInner P 𝒳 Y, IsUnitBoundAt C.toScales cr H₁
    (ℓ.toDomainSeq.toDomSeq.sc x) (C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) β x
    (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e)
    (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e)
  /-- The first line of `eq:third-inside-bounds`: `D^*D ℋ'`. -/
  inner_second_le : ∀ x ∈ ℓ.thirdBoxInner P 𝒳 Y, ∀ μ,
    C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 *
      ‖Ds2 (C.spacing 0 : ℂ) cr (D1 (C.spacing 0 : ℂ) cr H₁) μ x‖ ≤
        oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e
  /-- The second line of `eq:third-inside-bounds`: `ℋ''` and its first differences. -/
  real_le : ∀ x ∈ ℓ.thirdBoxInner P 𝒳 Y, IsUnitBoundAt C.toScales D.half H₂
    (ℓ.toDomainSeq.toDomSeq.sc x) (C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) β x
    (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e)
    (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e)
  /-- The second line of `eq:third-inside-bounds`: `D^*D ℋ''`. -/
  real_second_le : ∀ x ∈ ℓ.thirdBoxInner P 𝒳 Y, ∀ μ,
    C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 *
      ‖Ds2 (C.spacing 0 : ℂ) D.half (D1 (C.spacing 0 : ℂ) D.half H₂) μ x‖ ≤
        oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e
  /-- The third line of `eq:third-inside-bounds`: `ℋ'''` and its first differences, on `K₂`. -/
  surface_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y, IsUnitBoundAt C.toScales 1 D.surfaceForm
    (P.oldOrder n) (C.L ^ P.oldOrder n) β x e e
  /-- The third line of `eq:third-inside-bounds`: `D^*D ℋ'''`. -/
  surface_second_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y, ∀ μ, C.spacing (P.oldOrder n) ^ 3 *
    ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 D.surfaceForm) μ x‖ ≤ e
  /-- The transformations are near the identity. -/
  innerGauge_le : ∀ x ∈ ℓ.thirdBoxInner P 𝒳 Y, ‖(D.innerGauge x : Mat) - 1‖ ≤
    oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e
  realGauge_le : ∀ x ∈ ℓ.thirdBoxInner P 𝒳 Y, ‖(D.realGauge x : Mat) - 1‖ ≤
    oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e
  surfaceGauge_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y, ‖(D.surfaceGauge x : Mat) - 1‖ ≤ e

end Label

end CoreLean.WilsonLoop

end
