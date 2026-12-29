module

public import CoreLean.WilsonLoop.Core.CurrentMoveForms
public import CoreLean.WilsonLoop.Core.CutoffForms
public import CoreLean.WilsonLoop.Core.ThirdPairInside

/-!
# The five numbers of the forms of a second entry at one site

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:third-pair`(iv): the forms of
the second entry of the third pair are put together from those of the current of the base, from the
form `K₁` and the remainder `p₁` of `eq:chain-entry`, and from the curl `∂T''`.  This file has the
statements on such forms which do not refer to the third pair.

## Main definitions

* `IsChainEntry`: the conclusion of `eq:chain-entry`.

## Main statements

* `SecondEntryForms.IsOfSizeOn.of_near`: the five numbers at a site read the forms near this site.
* `SecondEntryForms.isOfSizeOn_ofMove_of_isUnitBoundAt`: the numbers of the forms `∂T`, `0`,
  `𝐅(U, T)` of the current of `e^{ia₀T}U`, from the bounds of `T`.
* `IsChainEntry.isFormOf_add`, `IsChainEntry.isOfSizeOn`: the forms `K + K₁`, `ψ`, `p + p₁` of the
  current of `W₁`, and the five numbers of `K₁` and `p₁`.

## References

* Core, `prop:third-pair`(iv), `eq:chain-entry`, `def:local-divergence-form`,
  `eq:local-divergence-size`, `eq:current-remainder`.
-/

@[expose] public section

open Finset

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa LatticePaths Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- An interior bond of `X` is one of `X'`, if the sites of `X` next to its first end lie in
`X'`. -/
theorem mem_innerBondsIn_of_forall_mem {m : ℕ} [NeZero m] {X X' : Finset (Site m)}
    {b : Fin 4 × Site m} (hb : b ∈ innerBondsIn X)
    (h : ∀ z ∈ X, dinf b.2 z ≤ 1 → z ∈ X') : b ∈ innerBondsIn X' := by
  have h₁ := mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1
  have near {z : Site m} (hz : z ∈ siteNbhd {b.2} 1) (hz' : z ∈ X) : z ∈ X' := by
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
    rw [mem_singleton.1 hw, dinf_comm] at hzw
    exact h z hz' hzw
  exact mem_innerBondsIn.2 fun ν hν ↦
    ⟨fun _ hz ↦ near ((mem_innerBondsIn.1 h₁ ν hν).1 hz) ((mem_innerBondsIn.1 hb ν hν).1 hz),
      fun _ hz ↦ near ((mem_innerBondsIn.1 h₁ ν hν).2 hz) ((mem_innerBondsIn.1 hb ν hν).2 hz)⟩

namespace SecondEntryForms

variable {S : Scales} {F F' : SecondEntryForms N S.size} {U : Config N S.size}
  {X X₀ : Finset (Site S.size)} {x : Site S.size} {j : ℕ} {β γ : ℝ}

/-- **The five numbers at a site read the forms near this site** (Core,
`eq:local-divergence-size`): forms `F'` on `X` have at `x` the numbers of forms `F` on `X₀`, if the
sites of `X` within `a_j + 2a₀` of `x` lie in `X₀`, if `K` and `ψ` are the same at the sites within
`a_j` of `x`, and if `p` is the same at the interior bonds which begin at `x`. -/
theorem IsOfSizeOn.of_near (hs : F.IsOfSizeOn U X₀ {x} j β γ)
    (hX : ∀ z ∈ X, dinf x z ≤ S.L ^ j + 2 → z ∈ X₀)
    (hK : ∀ z, d1 x z ≤ S.L ^ j → ∀ μ ν, F'.K μ ν z = F.K μ ν z)
    (hψ : ∀ z, d1 x z ≤ S.L ^ j → F'.ψ z = F.ψ z)
    (hp : ∀ μ, (μ, x) ∈ innerBondsIn X → F'.p μ x = F.p μ x) :
    F'.IsOfSizeOn U X {x} j β γ := by
  have h₀ : d1 x x ≤ S.L ^ j := by simp [d1_self]
  -- the box of the cells of a pair of sites
  have box {cell : Set (Fin 4 → ℤ)} (hc : ∀ o ∈ cell, ∀ ν, o ν ∈ Set.Icc 0 2) {x' : Site S.size}
      (hd : d1 x x' ≤ S.L ^ j) {z : Fin 4 → ℤ}
      (hz : z ∈ boxHull (cell ∪ (displacement x x' +ᵥ cell))) (hzX : ofs x z ∈ X) :
      ofs x z ∈ X₀ := by
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 (ofs_mem_siteNbhd_of_mem_boxHull hc hz)
    rw [mem_singleton.1 hw, dinf_comm] at hzw
    exact hX _ hzX (hzw.trans (Nat.add_le_add_right hd 2))
  have hcor {μ ν : Fin 4} (h : plaqCorners x μ ν ⊆ X) : plaqCorners x μ ν ⊆ X₀ := fun z hz ↦ by
    refine hX z (h hz) ((?_ : dinf x z ≤ 2).trans (Nat.le_add_left _ _))
    have s₁ := dinf_self_add_unit x μ
    have s₂ := dinf_self_add_unit x ν
    have s₃ := (dinf_triangle x (x + unit _ μ) (x + unit _ μ + unit _ ν)).trans
      (add_le_add s₁ (dinf_self_add_unit _ ν))
    simp only [plaqCorners, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simp
    all_goals omega
  have hx (h : x ∈ X) : x ∈ X₀ := hX x h (by simp)
  have hx' {x' : Site S.size} (h : x' ∈ X) (hd : d1 x x' ≤ S.L ^ j) : x' ∈ X₀ :=
    hX x' h ((dinf_le_d1 x x').trans (hd.trans (Nat.le_add_right _ _)))
  refine ⟨fun y hy μ ν h ↦ ?_, fun i y x' δ hy hyX hδ h0 hd h ↦ ?_, fun y hy h ↦ ?_,
    fun i y x' δ hy hyX hδ h0 hd h ↦ ?_, fun b hb hbx ↦ ?_⟩
  · obtain rfl := mem_singleton.1 hy
    rw [hK y h₀]
    exact hs.K_le y hy μ ν (hcor h)
  · obtain rfl := mem_singleton.1 hy
    simp only [hK _ hd, hK _ h₀]
    exact hs.K_holder i y x' δ hy (hx' hyX hd) hδ h0 hd
      fun z hz ↦ box (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) hd hz (h z hz)
  · obtain rfl := mem_singleton.1 hy
    rw [hψ y h₀]
    exact hs.ψ_le y hy (hx h)
  · obtain rfl := mem_singleton.1 hy
    simp only [hψ _ hd, hψ _ h₀]
    exact hs.ψ_holder i y x' δ hy (hx' hyX hd) hδ h0 hd
      fun z hz ↦ box (fun _ ho ↦ mem_Icc_of_mem_siteCell ho) hd hz (h z hz)
  · obtain ⟨μ, y⟩ := b
    obtain rfl : y = x := mem_singleton.1 hbx
    rw [hp μ hb]
    exact hs.p_le (μ, y) (mem_innerBondsIn_of_forall_mem hb fun z hz hd ↦
      hX z hz (hd.trans (Nat.le_add_left _ _ |>.trans' (by norm_num)))) hbx

/-- **The five numbers of the forms `D_U T`, `0`, `𝐅(U, T)`** of the current of `e^{ia₀T}U` (Core,
the proof of `prop:third-pair`(iv)) at a site `x`, in a unit `a_j`: at most `512N m`, if the field
`T` and its first differences with their modulus are at most `m` near `x`, and the plaquettes of `U`
there at most `t(a₀/a_j)²`, for small `t` and `m`. -/
theorem isOfSizeOn_ofMove_of_isUnitBoundAt [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U) {T : Form1 N S.size} {m t : ℝ}
    (hT : IsUnitBoundAt S U T j (S.L ^ j) β x m m) (hc : ∀ b ∈ bondsIn X, T b.1 b.2 ∈ G.lieC)
    (hP : ∀ μ ν y, d1 x y ≤ 1 →
      hs (((plaq U ν μ y : GLN) : Mat) - 1) ≤ t * (S.spacing 0 / S.spacing j) ^ 2)
    (ht : t ≤ 1 / (512 * √N)) (hm : m ≤ 1 / (48 * √N)) :
    (ofMove (S.spacing 0 : ℂ) hG U U T).IsOfSizeOn U X {x} j β (512 * N * m) := by
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  have hL : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ S.L_pos
  have hm₀ := hT.nonneg
  have hj := S.spacing_pos j
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h2 : 2 * m ≤ 512 * N * m := by nlinarith
  have near {ν : Fin 4} {y : Site S.size} (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
      d1 x y ≤ 1 := by
    rcases mem_insert.1 hy with rfl | hy
    · simp [d1_self]
    · rw [mem_singleton.1 hy]
      exact (d1_site_plus hn ⟨x, ν, false⟩).le
  refine isOfSizeOn_ofMove (fun μ hb ↦ ?_) ?_ fun z hz δ hδ ↦ ?_
  · exact pow_mul_norm_currentRemainder_le hG hGc hU (S.spacing_monotone (Nat.zero_le j)) hc hb
      (fun ν _ y hy ↦ hT.unitNorm_le y ((near hy).trans hL))
      (fun ν _ y hy ↦ hP μ ν y (near hy)) ht hm
  · have h := hT.unitNorm_le x (by simp [d1_self])
    have h' : S.spacing j ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U T i x‖ ≤ m :=
      (le_add_of_nonneg_left (by positivity)).trans h
    refine le_trans ?_ h2
    calc _ ≤ S.spacing j ^ 2 * (2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U T i x‖) := by
          gcongr
          refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (norm_sub_le _ _).trans ?_
          have e₁ := norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U T i x) (i.1, i.2)
          have e₂ := norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U T i x) (i.2, i.1)
          rw [two_mul]
          exact add_le_add e₁ e₂
      _ ≤ _ := by linarith
  · have h := hT.gradIncrement_le z δ hδ hz
    have h₀ : 0 ≤ ((d1 x z : ℝ) / S.L ^ j) ^ β := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 h₀)
    calc _ ≤ S.spacing j ^ 2 * (2 * gradIncrement U T x z δ) := by
          gcongr
          refine (pi_norm_le_iff_of_nonneg (by unfold gradIncrement; positivity)).2 fun i ↦ ?_
          have e₁ := norm_le_pi_norm (fun i ↦ Ad (U.hol δ) (gradU (S.spacing 0 : ℂ) U T i z) -
            gradU (S.spacing 0 : ℂ) U T i x) (i.1, i.2)
          have e₂ := norm_le_pi_norm (fun i ↦ Ad (U.hol δ) (gradU (S.spacing 0 : ℂ) U T i z) -
            gradU (S.spacing 0 : ℂ) U T i x) (i.2, i.1)
          have e : Ad (U.hol δ) (D1 (S.spacing 0 : ℂ) U T i.1 i.2 z) -
              D1 (S.spacing 0 : ℂ) U T i.1 i.2 x =
              (Ad (U.hol δ) (gradU (S.spacing 0 : ℂ) U T (i.1, i.2) z) -
                gradU (S.spacing 0 : ℂ) U T (i.1, i.2) x) -
              (Ad (U.hol δ) (gradU (S.spacing 0 : ℂ) U T (i.2, i.1) z) -
                gradU (S.spacing 0 : ℂ) U T (i.2, i.1) x) := by
            simp only [D1, gradU, Ad_sub]
            abel
          rw [e, two_mul]
          exact (norm_sub_le _ _).trans (add_le_add e₁ e₂)
      _ ≤ _ := by linarith

end SecondEntryForms

/-! ### The entry of a chain -/

/-- **The conclusion of `eq:chain-entry`** (Core, `prop:chain-excess`), for the move
`W₁ = e^{ia₀𝔶₁}W₀` of a base: `J(W₁) - J(W₀) = D^*_U K₁ + p₁` with `K₁ = D_{W₀}𝔶₁` at the interior
bonds of the domain `Y = Y₁ ∖ 𝒲₂` of the third link, and in the units of the sequence `D` of this
link the remainder `p₁`, the form `K₁`, and its increments along the shortest paths are at most
`5125N`, `6` and `24(|x - z|₁/a(x))^β` times `q(x)`, which is `C𝔫₁(x)` in the Core. -/
def IsChainEntry {S : Scales} {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R)
    {G : GaugeGroup N} (hG : G.LieInput) (U W₀ : Config N S.size) (y₁ : Form1 N S.size)
    (Y : Finset (Site S.size)) (β : ℝ) (q : Site S.size → ℝ) : Prop :=
  (SecondEntryForms.ofMove (S.spacing 0 : ℂ) hG U W₀ y₁).IsFormOf G (S.spacing 0 : ℂ) U Y (fun b ↦
      current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y₁ W₀) b.1.1 b.1.2 -
        current (S.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2) ∧
    ∀ x ∈ Y,
      (∀ μ, (μ, x) ∈ innerBondsIn Y → D.spacingAt x ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y₁ W₀) μ x -
          current (S.spacing 0 : ℂ) hG W₀ μ x -
          Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) W₀ y₁) μ x‖ ≤ 5125 * N * q x) ∧
      D.spacingAt x ^ 2 *
          ‖fun i : Fin 4 × Fin 4 ↦ D1 (S.spacing 0 : ℂ) W₀ y₁ i.1 i.2 x‖ ≤ 6 * q x ∧
      ∀ z, d1 x z ≤ S.L ^ D.toDomSeq.sc x → ∀ γ, IsShortest x z γ →
        D.spacingAt x ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
            Ad (U.hol γ) (D1 (S.spacing 0 : ℂ) W₀ y₁ i.1 i.2 z) -
              D1 (S.spacing 0 : ℂ) W₀ y₁ i.1 i.2 x‖ ≤
          24 * ((d1 x z : ℝ) / S.L ^ D.toDomSeq.sc x) ^ β * q x

namespace IsChainEntry

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R} {G : GaugeGroup N}
  {hG : G.LieInput} {U U' W₀ W₁ : Config N S.size} {y₁ : Form1 N S.size}
  {Y : Finset (Site S.size)} {β γ : ℝ} {q : Site S.size → ℝ} {F₀ : SecondEntryForms N S.size}

/-- The number `q(x)` is not negative. -/
theorem nonneg (h : IsChainEntry D hG U W₀ y₁ Y β q) {x : Site S.size} (hx : x ∈ Y) : 0 ≤ q x := by
  have h₂ := (h.2 x hx).2.1
  have : 0 ≤ D.spacingAt x ^ 2 *
      ‖fun i : Fin 4 × Fin 4 ↦ D1 (S.spacing 0 : ℂ) W₀ y₁ i.1 i.2 x‖ := by positivity
  linarith

/-- **The five numbers of `K₁` and `p₁`** at a site, in its unit (Core, `prop:chain-excess`). -/
theorem isOfSizeOn [NeZero N] (h : IsChainEntry D hG U W₀ y₁ Y β q) {x : Site S.size}
    (hx : x ∈ Y) :
    (SecondEntryForms.ofMove (S.spacing 0 : ℂ) hG U W₀ y₁).IsOfSizeOn U Y {x} (D.toDomSeq.sc x) β
      (5125 * N * q x) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.2 x hx
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hq : 24 * q x ≤ 5125 * N * q x := by nlinarith [h.nonneg hx]
  refine SecondEntryForms.isOfSizeOn_ofMove h₁ (h₂.trans (by linarith [h.nonneg hx]))
    fun z hz δ hδ ↦ (h₃ z hz δ hδ).trans ?_
  rw [mul_right_comm]
  gcongr

/-- **The forms `K + K₁`, `ψ`, `p + p₁`** (Core, the proof of `prop:third-pair`(iv)): if `K`, `ψ`,
`p` are forms of the current of the base `W₀`, these are forms of the current of `W₁`. -/
theorem isFormOf_add [NeZero N] (h : IsChainEntry D hG U W₀ y₁ Y β q)
    (hW : EqOnBondsIn Y W₁ (expMul (S.spacing 0 : ℂ) y₁ W₀))
    (hF₀ : F₀.IsFormOf G (S.spacing 0 : ℂ) U Y
      fun b ↦ current (S.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2) :
    (F₀ + .ofMove (S.spacing 0 : ℂ) hG U W₀ y₁).IsFormOf G (S.spacing 0 : ℂ) U Y
      fun b ↦ current (S.spacing 0 : ℂ) hG W₁ b.1.1 b.1.2 := by
  have h' := hF₀.add hG h.1
  refine ⟨h'.K_mem, h'.K_antisymm, h'.ψ_mem, h'.p_mem, fun b hb ↦ ?_⟩
  rw [← h'.eq b hb, current_congr_of_eqOnBondsIn _ hG hW hb]
  simp

end IsChainEntry

end CoreLean.WilsonLoop

end
