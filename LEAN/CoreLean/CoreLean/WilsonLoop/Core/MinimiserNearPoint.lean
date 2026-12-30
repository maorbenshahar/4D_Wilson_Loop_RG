module

public import CoreLean.ShortestExists
public import CoreLean.WilsonLoop.Core.BoxGaugeRegular
public import CoreLean.WilsonLoop.Core.BoxTorusExtension
public import CoreLean.WilsonLoop.Core.TwoRunSequence

/-!
# The minimisers near a point

A regular configuration is regular near every site `y` at the unit `a_{j(y)}` of the layer of `y`:
on the sites within a distance of the order of `M a_{j(y)}` from `y` it is `e^{ia₀A}` in a gauge,
where `A` and its first differences are small in the unit `a_{j(y)}`, and the first differences are
Hölder continuous.  This is the form in which the comparison of two runs uses `thm:minimiser`(iv)
of the Core (Supplement, `Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`,
`lem:minimiser-near-point`).

## Main statements

* `CoreLean.WilsonLoop.IsBoxFrame.norm_gradU_sub_le`: the Hölder bound of a frame for sites at any
  distance.
* `CoreLean.WilsonLoop.IsBoxFrame.succ`: a frame in the unit `a_n` is one in the unit `a_{n+1}`.
* `CoreLean.WilsonLoop.exists_boxFrame_near_of_mem_regularFields`: the gauge near a site, for every
  configuration of `𝔘_W(α)`.
* `CoreLean.WilsonLoop.exists_boxFrame_near_of_isMinimal`: **`lem:minimiser-near-point`**, for the
  minimal configurations of the two runs.

## Implementation notes

* **The proof** applies the box theorem of `Core/BoxGaugeRegular.lean` in the unit `a_{j-1}`: by the
  separation of the domains the sites within `R M a_{j-1}` of a site of `Ω_j` lie in `Ω_{j-1}`.  The
  source chooses the unit `a_j` or `a_{j+1}` by the distance of `y` from `Ω_{j+1}`; that choice is
  contained in the box theorem (`DomainSeq.exists_index_siteNbhd`).
* **The constants.**  The source has `8 R₂M₁B₃ε₁` and `4 R₂M₁B₄(β)ε₁`.  Here the bounds are
  `B(β) R₂M₁B₃ε₁`, where `B(β)` depends on `G`, `L` and `β`, under the condition
  `R₂M₁B₃ε₁ ≤ c`, and `L^{m₀} ≤ R₂M₁` is asked for, with `c > 0` and `m₀` which depend on `G`
  and `L`, as in `Core/BoxGaugeRegular.lean`.

## References

* Supplement, `lem:minimiser-near-point`, `eq:minimiser-near-point`, `eq:equal-data-separation`;
  Core, `thm:minimiser`(iv), `lem:box-gauge`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports

variable {N : ℕ}

/-! ### The Hölder bound of a frame at any distance, and the next unit -/

section Frame

variable {S : Scales} {G : GaugeGroup N} {n : ℕ} {β t : ℝ} {Λ : Finset (Site S.size)}
  {U : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N S.size}
  {x z : Site S.size}

/-- The increment of the first differences at the trivial gauge field. -/
theorem gradIncrement_one (γ : List (Bond S.size)) :
    gradIncrement 1 A x z γ = ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i z -
      gradU (S.spacing 0 : ℂ) 1 A i x‖ := by
  have h : (1 : Config N S.size).hol γ = 1 := RelativeAverage.hol_oneC γ
  simp only [gradIncrement, h, Ad_one]

namespace IsBoxFrame

variable (h : IsBoxFrame S G n β t Λ U v A)
include h

/-- `a_n² ‖∇A‖ ≤ t` at the inner sites. -/
theorem norm_gradU_le (hx : IsInnerSite Λ x) :
    S.spacing n ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i x‖ ≤ t := by
  have := h.unitNorm_le x hx
  have h₀ := mul_nonneg (S.spacing_pos n).le (norm_nonneg fun μ ↦ A μ x)
  rw [unitNorm] at this
  linarith

/-- **The Hölder bound of the first differences at any distance**: beyond the distance `a_n` it
holds with the factor `2`, by the bound of the first differences. -/
theorem norm_gradU_sub_le (hβ : 0 ≤ β) (hx : IsInnerSite Λ x) (hz : IsInnerSite Λ z) :
    S.spacing n ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i z -
      gradU (S.spacing 0 : ℂ) 1 A i x‖ ≤ 2 * t * ((d1 x z : ℝ) / S.L ^ n) ^ β := by
  have hLn : (0 : ℝ) < S.L ^ n := pow_pos (by exact_mod_cast S.L_pos) n
  have ht : 0 ≤ t := le_trans (by positivity) (h.norm_gradU_le hx)
  rcases le_or_gt (d1 x z) (S.L ^ n) with hd | hd
  · obtain ⟨γ, hγ⟩ := exists_shortest x z
    have := h.gradIncrement_le x z γ hx hz hγ hd
    rw [gradIncrement_one] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have h₁ : 1 ≤ ((d1 x z : ℝ) / S.L ^ n) ^ β :=
      Real.one_le_rpow ((one_le_div hLn).2 (by exact_mod_cast hd.le)) hβ
    have h₂ := mul_le_mul_of_nonneg_left
      (norm_sub_le (fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i z)
        fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i x)
      (sq_nonneg (S.spacing n))
    have h₃ := h.norm_gradU_le hx
    have h₄ := h.norm_gradU_le hz
    calc _ ≤ 2 * t := h₂.trans (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁

/-- **A frame in the unit `a_n` is one in the unit `a_{n+1} = L a_n`**, with the constant
`2 L³ t`. -/
theorem succ (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) :
    IsBoxFrame S G (n + 1) β (2 * S.L ^ 3 * t) Λ U v A := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := by linarith
  have hs := S.spacing_succ n
  have hL₁ : (S.L : ℝ) ≤ 2 * S.L ^ 3 := by nlinarith [pow_le_pow_right₀ hL (show 1 ≤ 3 by norm_num)]
  have hL₂ : (S.L : ℝ) ^ 2 ≤ 2 * S.L ^ 3 := by
    nlinarith [pow_le_pow_right₀ hL (show 2 ≤ 3 by norm_num)]
  refine ⟨h.gauge_mem, h.form_mem, h.gauge_eq, fun b hb ↦ ?_, fun x hx ↦ ?_,
    fun x z γ hx hz _ _ ↦ ?_⟩
  · rw [hs, mul_assoc]
    exact mul_le_mul hL₁ (h.norm_le b hb) (mul_nonneg (S.spacing_pos n).le (norm_nonneg _))
      (by positivity)
  · refine le_trans ?_ (mul_le_mul hL₂ (h.unitNorm_le x hx)
      (unitNorm_nonneg (S.spacing_pos n).le) (by positivity))
    rw [unitNorm, unitNorm, hs, mul_add, mul_pow, ← mul_assoc, ← mul_assoc]
    have : (S.L : ℝ) ≤ S.L ^ 2 := by nlinarith
    have := S.spacing_pos n
    gcongr
  · have hp : ((d1 x z : ℝ) / S.L ^ n) ^ β ≤ S.L * ((d1 x z : ℝ) / S.L ^ (n + 1)) ^ β := by
      have e : (d1 x z : ℝ) / S.L ^ n = S.L * ((d1 x z : ℝ) / S.L ^ (n + 1)) := by
        rw [pow_succ]; field_simp
      rw [e, Real.mul_rpow hL₀.le (by positivity)]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le hL hβ₁
    rw [gradIncrement_one, hs, mul_pow, mul_assoc]
    calc _ ≤ (S.L : ℝ) ^ 2 * (2 * t * (S.L * ((d1 x z : ℝ) / S.L ^ (n + 1)) ^ β)) := by
          refine mul_le_mul_of_nonneg_left ((h.norm_gradU_sub_le hβ hx hz).trans ?_) (by positivity)
          gcongr
      _ = _ := by ring

/-- A frame with a constant is one with every larger constant. -/
theorem mono_const {t' : ℝ} (ht : t ≤ t') : IsBoxFrame S G n β t' Λ U v A :=
  { h with
    norm_le := fun b hb ↦ (h.norm_le b hb).trans ht
    unitNorm_le := fun x hx ↦ (h.unitNorm_le x hx).trans ht
    gradIncrement_le := fun x z γ hx hz hγ hd ↦ (h.gradIncrement_le x z γ hx hz hγ hd).trans
      (mul_le_mul_of_nonneg_right ht (by positivity)) }

end IsBoxFrame

end Frame

/-! ### The ball as a cube -/

/-- **A ball which is smaller than the torus is a cube**: the ball of radius `ρ` about `c` is the
cube of side `2ρ + 1` with the least corner `c - (ρ, …, ρ)`. -/
theorem siteBox_eq_box {m : ℕ} [NeZero m] (c : Site m) {ρ : ℕ} (hρ : 2 * ρ + 1 < m) :
    siteBox c ρ = Cubes.box (fun μ ↦ c μ - (ρ : ZMod m)) fun _ ↦ 2 * ρ + 1 := by
  ext x
  rw [Cubes.mem_box]
  refine ⟨fun hx μ ↦ Cubes.mem_arc.2 (Nat.lt_succ_of_le (val_sub_ballBox_corner_le hρ hx μ)),
    fun hx ↦ mem_siteBox.2 (dinf_le_iff.2 fun μ ↦ ?_)⟩
  have h₁ := Cubes.mem_arc.1 (hx μ)
  have e : x μ - c μ = (((x μ - (c μ - (ρ : ZMod m))).val - ρ : ℤ) : ZMod m) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  rw [e]
  exact (cd_intCast_le _).trans (by omega)

/-! ### The gauge near a site -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The sites near a site of `Ω_j` lie in `Ω_{j-1}`** (Supplement, `eq:equal-data-separation`). -/
theorem DomainSeq.siteBox_subset_Ω_pred {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) {i ρ : ℕ} {y : Site S.size} (hy : y ∈ D.Ω (i + 1)) (hi : i < S.k)
    (hρ : ρ ≤ R * S.L ^ e * S.L ^ i) : siteBox y ρ ⊆ D.Ω i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · rw [D.Ω_zero]
    exact subset_univ _
  · intro x hx
    by_contra hxi
    have := D.sep i hi₀ hi x (mem_compl.2 hxi) y hy
    have := mem_siteBox.1 hx
    omega

/-- **A regular configuration near a site** (Supplement, `lem:minimiser-near-point`, for a
configuration in `𝔘_W(α)`; see the implementation notes).  There are `m₀`, `c > 0` and
`B(β) ≥ 0`, which depend on `G` and `L` only, with the following property.  Let `D` be a sequence of
domains with a block size `L^e ≥ L M`, `M ≥ L^{m₀}`, a separation of at least `27` and
`10 L^e < L^{m_𝕋}`, and `W ⊇ Ω₁` a set of sites.  Then every `U ∈ 𝔘_W(α)` with `M α ≤ c` has, for
every site `y` of the layer `j` whose neighbourhood of the radius `2 L M a_j` lies in `W`, a gauge
`v` with `U^v = e^{ia₀A}` on the sites within `M a_j` of `y`, and `(v, A)` is a frame there in the
unit `a_j`, with the constant `B(β) M α` for every exponent `0 < β < 1`. -/
theorem exists_boxFrame_near_of_mem_regularFields (hG : G.LieInput) {L : ℕ} (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (B : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ B β) ∧
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
        (D : DomainSeq S e he R) {M : ℕ}, L ^ m₀ ≤ M → L * M ≤ L ^ e → 27 ≤ R →
        10 * L ^ e < L ^ S.mT →
      ∀ {W : Finset (Site S.size)}, D.Ω 1 ⊆ W →
      ∀ {α : ℝ}, 0 ≤ α → M * α ≤ c → ∀ {U : SupportField G W}, U ∈ regularFields D W hG α →
      ∀ (y : Site S.size), siteBox y (2 * (L * M * L ^ D.toDomSeq.sc y)) ⊆ W →
      ∃ (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N S.size),
        ∀ β : ℝ, 0 < β → β < 1 → IsBoxFrame S G (D.toDomSeq.sc y) β (B β * (M * α))
          (siteBox y (M * L ^ D.toDomSeq.sc y)) (U.extend 1).toConfig v A := by
  obtain ⟨m₀, c, B, B', hc, hB, hB', H⟩ := exists_boxGauge_of_mem_regularFields (G := G) hG hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hB₀ : ∀ β, 0 ≤ B' β := fun β ↦ hB.trans (hB' β)
  refine ⟨m₀, c / L, fun β ↦ 2 * L ^ 3 * (B' β * L), by positivity,
    fun β ↦ by have := hB₀ β; positivity, ?_⟩
  intro S hSL e he R D M hM hMe hR hmT W hW α hα hαc U hU y hy
  subst hSL
  have : NeZero R := ⟨by omega⟩
  set j := D.toDomSeq.sc y with hj
  have hjk : j ≤ S.k := D.toDomSeq.sc_le y
  -- the unit `a_n` of the box theorem, with `n = j - 1`, or `n = 0` for `j = 0`
  set n := j - 1 with hn
  have hnj : S.L ^ n ≤ S.L ^ j := Nat.pow_le_pow_right S.L_pos (by omega)
  have hjn : S.L ^ j ≤ S.L * S.L ^ n := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right S.L_pos (by omega)
  have hMpos : 0 < M := (pow_pos S.L_pos _).trans_le hM
  have hLn : 0 < S.L ^ n := pow_pos S.L_pos n
  set ρ := M * S.L ^ j with hρ
  have hρn : ρ ≤ S.L * M * S.L ^ n := by
    rw [hρ, mul_comm S.L M, mul_assoc]
    exact Nat.mul_le_mul_left _ hjn
  have h₁ : 1 ≤ S.L * M * S.L ^ n := Nat.mul_pos (Nat.mul_pos S.L_pos hMpos) hLn
  have h₂ : S.L ^ n ≤ S.L * M * S.L ^ n := Nat.le_mul_of_pos_left _ (Nat.mul_pos S.L_pos hMpos)
  -- the cube is smaller than the torus
  have hsize : 5 * (S.L * M * S.L ^ n) < S.size := by
    have h₃ : S.L * M * S.L ^ n ≤ S.L ^ e * S.L ^ S.k :=
      Nat.mul_le_mul hMe (Nat.pow_le_pow_right S.L_pos (by omega))
    have h₄ : 10 * S.L ^ e * S.L ^ S.k < S.L ^ S.mT * S.L ^ S.k :=
      Nat.mul_lt_mul_of_pos_right hmT (pow_pos S.L_pos _)
    rw [Scales.size, pow_add]
    linarith
  have hball : siteBox y ρ = Cubes.box (fun μ ↦ y μ - (ρ : ZMod S.size)) fun _ ↦ 2 * ρ + 1 :=
    siteBox_eq_box y (by omega)
  have hnbhd : siteNbhd (siteBox y ρ) (S.L * M * S.L ^ n) ⊆
      siteBox y (2 * (S.L * M * S.L ^ n)) := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hx
    have := mem_siteBox.1 hz
    have := dinf_triangle x z y
    exact mem_siteBox.2 (by omega)
  have hΩ : siteBox y (2 * (S.L * M * S.L ^ n)) ⊆ D.Ω n := by
    have hyj := (mem_sdiff.1 (D.mem_sdiff_sc y)).1
    rw [← hj] at hyj
    rcases Nat.eq_zero_or_pos j with h₀ | h₀
    · rw [hn, h₀, D.Ω_zero]
      exact subset_univ _
    · refine D.siteBox_subset_Ω_pred (by rwa [hn, Nat.sub_add_cancel h₀]) (by omega) ?_
      calc 2 * (S.L * M * S.L ^ n) ≤ R * (S.L ^ e * S.L ^ n) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hMe)
        _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨v, A, hA⟩ := H rfl D (M := S.L * M) (hM.trans (Nat.le_mul_of_pos_left _ S.L_pos)) hMe hR
    (n := n) (by omega) (x₀ := fun μ ↦ y μ - (ρ : ZMod S.size)) (q := 2 * ρ + 1) (by omega)
    (by omega) (by omega) hW
    (hball ▸ subset_inter ((hnbhd.trans (siteBox_mono y (by gcongr))).trans hy) (hnbhd.trans hΩ)) hα
    (by
      rw [le_div_iff₀ (by linarith)] at hαc
      push_cast
      linarith) hU
  refine ⟨v, A, fun β hβ hβ₁ ↦ ?_⟩
  have h := hA.isBoxFrame β hβ hβ₁
  have ht : 0 ≤ B' β * ((S.L * M : ℕ) * α) := mul_nonneg (hB₀ β) (by positivity)
  have e : 2 * (S.L : ℝ) ^ 3 * (B' β * ((S.L * M : ℕ) * α)) =
      2 * S.L ^ 3 * (B' β * S.L) * (M * α) := by push_cast; ring
  rw [← hball] at h
  rw [← e]
  rcases Nat.eq_zero_or_pos j with h₀ | h₀
  · have hn₀ : n = j := by omega
    rw [hn₀] at h
    refine h.mono_const (le_mul_of_one_le_left ht ?_)
    nlinarith [one_le_pow₀ hLr (n := 3)]
  · have := h.succ hβ.le hβ₁.le ht
    rwa [hn, Nat.sub_add_cancel h₀] at this

omit [ConnectedSpace G.carrier] in
/-- (H1) contains `L R₂M₁ ≤ M` for the block size `M = L^e`. -/
theorem MinimiserConstants.EqualData.L_mul_le {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ}
    {K : MinimiserConstants G r L} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {V : Data G S} {ε₁ : ℝ} (E : K.EqualData hr D V ε₁) :
    L * (K.R₂ * K.M₁) ≤ L ^ e := by
  refine le_trans ?_ E.le_M
  rw [← mul_assoc]
  gcongr
  exact Nat.le_succ _

/-- **The minimisers near a point** (Supplement, `lem:minimiser-near-point`; see the implementation
notes for the constants).  There are `m₀`, `c > 0` and `B(β) ≥ 0`, which depend on `G` and `L` only,
such that under (H1) and (H2), with `m₀ ≤ eM₁` for `M₁ = L^{eM₁}` and `R₂M₁B₃ε₁ ≤ c`, a minimal
configuration `U^A` of run A and a minimal configuration `U^B` of run B have at every site `y` a
gauge `v` on `Q_y`, the sites within `R₂M₁a_j` of `y`, with `U^v = e^{ia₀A}` and the bounds
`eq:minimiser-near-point`, where `a_j` is the unit of the layer of `y`, `a₀` is the spacing of the
finest lattice of the run, and the constant is `B(β) R₂M₁B₃ε₁`. -/
theorem exists_boxFrame_near_of_isMinimal (hG : G.LieInput) {L : ℕ} (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (B : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ B β) ∧
      ∀ {r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
        m₀ ≤ K.eM₁ →
      ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {V : Data G S}
        {ε₁ : ℝ}, K.EqualData hr D V ε₁ → (K.R₂ * K.M₁ : ℕ) * (K.B₃ * ε₁) ≤ c →
      (∀ {U : SupportField G univ}, IsMinimal hr D univ hG K.a₀v V U → ∀ y : Site S.size,
        ∃ (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N S.size),
          ∀ β : ℝ, 0 < β → β < 1 → IsBoxFrame S G (D.toDomSeq.sc y) β
            (B β * ((K.R₂ * K.M₁ : ℕ) * (K.B₃ * ε₁)))
            (siteBox y (K.R₂ * K.M₁ * L ^ D.toDomSeq.sc y)) (U.extend 1).toConfig v A) ∧
      ∀ {S' : Scales} {h : S.IsShift S'} {he' : e ≤ S'.mT} {D' : DomainSeq S' e he' R},
        D.IsShift h D' → ∀ (X : GField G (S'.cellNum 0)) {U : SupportField G univ},
        IsMinimal hr D' univ hG K.a₀v (V.shift h X) U → ∀ y : Site S'.size,
        ∃ (v : Site S'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N S'.size),
          ∀ β : ℝ, 0 < β → β < 1 → IsBoxFrame S' G (D'.toDomSeq.sc y) β
            (B β * ((K.R₂ * K.M₁ : ℕ) * (K.B₃ * ε₁)))
            (siteBox y (K.R₂ * K.M₁ * L ^ D'.toDomSeq.sc y)) (U.extend 1).toConfig v A := by
  obtain ⟨m₀, c, B, hc, hB, H⟩ := exists_boxFrame_near_of_mem_regularFields (G := G) hG hL
  refine ⟨m₀, c, B, hc, hB, ?_⟩
  intro r hr K hK hm S e he R D V ε₁ E hεc
  have := E.neZero_R
  have hα : 0 ≤ K.B₃ * ε₁ := mul_nonneg K.B₃_pos.le E.nonneg
  have hM : L ^ m₀ ≤ K.R₂ * K.M₁ :=
    (Nat.pow_le_pow_right K.L_pos hm).trans (Nat.le_mul_of_pos_left _ K.R₂_pos)
  refine ⟨fun {U} hU y ↦ ?_, fun {S' h he' D'} hD X U hU y ↦ ?_⟩
  · exact H E.L_eq D hM E.L_mul_le E.le_R E.ten_mul_lt (subset_univ _) hα hεc
      ((E.minimalOrbit hK).mem_regularFields_of_isMinimal E.nonneg E.le_a₁v E.isRegularData hU) y
      (subset_univ _)
  · exact H (h.L_eq.trans E.L_eq) D' hM E.L_mul_le E.le_R (h.mT_eq ▸ E.ten_mul_lt)
      (subset_univ _) hα hεc
      ((E.minimalOrbit_shift hK h).mem_regularFields_of_isMinimal E.nonneg E.le_a₁v
        ((hD.isRegularData_shift_univ_iff hr X V).2 E.isRegularData) hU) y (subset_univ _)

end CoreLean.WilsonLoop
