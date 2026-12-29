module

public import CoreLean.WilsonLoop.Core.BaseSmooth
public import CoreLean.WilsonLoop.Core.FactorFieldProduct
public import CoreLean.WilsonLoop.Core.FinerSmoothPair

/-!
# The argument pair in the second family — Core `prop:lower-scale-chain`, case (c)

## Main statements

`SecondMove.rep` gives the coordinates of a move of a smooth gauge field.
`secondMoveSize` records the cost of taking the product logarithm and expressing
the second entry with ordinary differences.

## Implementation notes

We use `IsSmoothPairRep` with exponent **zero** on the logarithm. Its (S2) at
zero is just the triangle inequality. This packages precisely the bounds needed
by `IsSmoothPairRep.smoothQuint_num`, without a Hölder hypothesis on ∇A′.

## References

Core `def:evaluation-pairs` (E3)–(E4), `lem:product`, `lem:base-smooth`,
`prop:finer-second-order`, `prop:lower-scale-chain`.
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {Q : Finset (Site S.size)}
  {i j : ℕ} {t r d β β' s : ℝ} {U : Config N S.size} {u : Site S.size → G.carrier}
  {A B : Form1 N S.size} {F : SecondEntryForms N S.size} {q : PairOn N Q}

/-- Case (c) of Core `prop:lower-scale-chain`. The radius `r` is ρ₁,ᵢ and `d` is
ρ₀,ᵢ/C_J. The second entry uses the original gauge field in both derivatives. -/
structure SecondMove (G : GaugeGroup N) (U : Config N S.size) (i : ℕ) (β r d : ℝ)
    (q : PairOn N Q) (B : Form1 N S.size) (F : SecondEntryForms N S.size) : Prop where
  /-- The configuration of the argument is the move by A′ = B. -/
  cfg : ∀ b, q.U b = expMul (S.spacing 0 : ℂ) B U b.1.1 b.1.2
  /-- The move has values in the complexified Lie algebra. -/
  mem : ∀ b ∈ bondsIn Q, B b.1 b.2 ∈ G.lieC
  /-- (E3) The supremum and first covariant differences in the unit aᵢ. -/
  field : IsFieldOfSize S U Q i r B
  /-- (E4) Divergence, gradient and remainder on the interior bonds. -/
  entry : F.IsFormOf G (S.spacing 0 : ℂ) U Q q.J
  /-- (E4) The five bounds of `eq:local-divergence-size` in the same unit. -/
  size : F.HasBaseSize U Q (S.spacing i) β d

/-- Common size for case (c) of Core `prop:lower-scale-chain`. Changing the
derivative in (E3) costs `1 + 8t`, and `lem:factor-field`(ii) adds the product
error. For (E4) the two component bounds add and the remainder costs at most
`1 + 32t ≤ 2` when `t ≤ 1/32`. -/
def secondMoveSize (t r d : ℝ) : ℝ :=
  max (t + (1 + 128 * t) * ((1 + 8 * t) * r)) (2 * d)

namespace SecondMove

open BaseSmooth

/-- Change the covariant derivative of (E3) to an ordinary derivative, as in
`lem:base-smooth`. Only the value estimate for the commutator is needed. -/
private theorem plain_field (ht : t ∈ Set.Icc (0 : ℝ) (1 / 32)) (hr : 0 ≤ r)
    (he : ∀ b ∈ bondsIn Q, U b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2))
    (hA : IsFieldOfSize S 1 Q i t A) (hB : IsFieldOfSize S U Q i r B) :
    IsFieldOfSize S 1 Q i ((1 + 8 * t) * r) B := by
  have hi := S.spacing_pos i
  refine ⟨fun b hb ↦ (hB.A_le b hb).trans (by nlinarith only [mul_nonneg ht.1 hr]), ?_⟩
  intro x μ ν hx
  obtain ⟨p, q, -, v⟩ := plaqCorners_subset_iff.1 hx
  have hb : (μ, x) ∈ bondsIn Q := mem_bondsIn.2 ⟨p, q⟩
  have h₁ : ‖A μ x‖ ≤ t / S.spacing i := (le_div_iff₀' hi).2 (hA.A_le (μ, x) hb)
  have h₂ : ‖B ν (x + unit _ μ)‖ ≤ r / S.spacing i :=
    (le_div_iff₀' hi).2 (hB.A_le (ν, x + unit _ μ) (mem_bondsIn.2 ⟨q, v⟩))
  have h := SpaceStability.efun_bound (S.spacing_pos 0)
    ((hA.spacing_zero_mul_norm_le (μ, x) hb).trans ht.2) (B ν (x + unit _ μ))
  rw [eq_sub_of_add_eq (Dfw_eq_add_efun (A := A) (B ν) (he (μ, x) hb)).symm]
  have ht₀ := ht.1
  have hh := h.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
    (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add (hB.grad_le x μ ν hx)
    (mul_le_mul_of_nonneg_left hh (sq_nonneg _))).trans_eq ?_
  field_simp

/-- The remainder of (E4) in the trivial background. The divergence contributes
`24t` by `eq:divergence-difference` and the gradient contributes `8t`. -/
private theorem plain_remainder [NeZero N] {J : bondsIn Q → Matrix (Fin N) (Fin N) ℂ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 32)) (hd : 0 ≤ d)
    (he : ∀ b ∈ bondsIn Q, U b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2))
    (hA : IsFieldOfSize S 1 Q i t A) (hF : F.IsFormOf G (S.spacing 0 : ℂ) U Q J)
    (hs : F.HasBaseSize U Q (S.spacing i) β d) (b) (hb : b ∈ innerBondsIn Q) :
    ‖(F.withConfig (S.spacing 0 : ℂ) 1 Q J).p b.1 b.2‖ ≤ 2 * d / S.spacing i ^ 3 := by
  have h₀ := S.spacing_pos 0
  have hi := S.spacing_pos i
  have ht₀ := ht.1
  have hV : EqOnBondsIn Q U (expMul (S.spacing 0 : ℂ) A 1) := fun c hc ↦ by
    rw [he c hc, expMul_one_apply, mul_smul]
  have hn (c) (hc : c ∈ bondsIn Q) := (le_div_iff₀' hi).2 (hA.A_le c hc)
  have hsmall : S.spacing 0 * (t / S.spacing i) ≤ 1 / 32 := by
    rw [← mul_div_assoc, div_le_iff₀ hi, mul_comm]
    exact mul_le_mul ht.2 (S.spacing_monotone i.zero_le) h₀.le (by norm_num)
  have hD := norm_Ds2_expMul_sub_le h₀ (G' := A) (K := F.K) (μ := b.1) (x := b.2)
    (k := d / S.spacing i ^ 2) hsmall (fun ν hν ↦ by
      obtain ⟨p, q, -, -⟩ := plaqCorners_subset_iff.1 (mem_innerBondsIn.1 hb ν hν).2
      exact hn (ν, _) (mem_bondsIn.2 ⟨p, q⟩))
    (fun ν hν ↦ (hs.K ν b.1).norm_le _ (mem_innerBondsIn.1 hb ν hν).2)
  have hb' := innerBondsIn_subset_bondsIn Q hb
  have hψ : ‖D0 (S.spacing 0 : ℂ) U F.ψ b.1 b.2 - D0 (S.spacing 0 : ℂ) 1 F.ψ b.1 b.2‖ ≤
      8 * (t / S.spacing i) * (d / S.spacing i ^ 2) := by
    rw [D0, D0, Dfw_eq_add_efun (A := A) _ (he b hb'), add_sub_cancel_left]
    exact (SpaceStability.efun_bound h₀ ((hA.spacing_zero_mul_norm_le b hb').trans ht.2) _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hn b hb') (by norm_num))
        (hs.ψ.norm_le _ (mem_bondsIn.1 hb').2) (norm_nonneg _) (by positivity))
  rw [hF.withConfig_p hb, Ds2_congr _ hV _ hb]
  refine norm_add₃_le.trans ((add_le_add (add_le_add (hs.p b hb) hD) hψ).trans ?_)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ht.2 hd]

/-- Package (E3) and (E4) in the ordinary differences used by the finer estimate.
The zero exponent makes the difference of two gradients a sum of two bounds. -/
private theorem pack (hQ : IsGeodesicallyConvexAt Q (S.spacing i))
    (ha : 3 * S.spacing 0 ≤ S.spacing i) (ht : t ≤ 1 / 32)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) (hs : 2 * d ≤ s)
    (hU : ∀ b ∈ bondsIn Q, U b.1 b.2 ∈ G.carrier)
    (he : ∀ b ∈ bondsIn Q, U b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2))
    (hA : IsFieldOfSize S 1 Q i t A)
    (hm : ∀ b ∈ bondsIn Q, B b.1 b.2 ∈ G.lieC)
    (hw : ∀ b, (q.gauge fun x ↦ u x).U b = expU ((I * S.spacing 0) • B b.1.1 b.1.2))
    (hB : IsFieldOfSize S 1 Q i s B)
    (hF : F.IsFormOf G (S.spacing 0 : ℂ) 1 Q (q.gauge fun x ↦ u x).J)
    (hK : ∀ μ ν, BaseComponent U (fun x ↦ plaqCorners x μ ν ⊆ Q) (S.spacing i) β d (F.K μ ν))
    (hψ : BaseComponent U (· ∈ Q) (S.spacing i) β d F.ψ)
    (hp : ∀ b ∈ innerBondsIn Q, ‖F.p b.1 b.2‖ ≤ 2 * d / S.spacing i ^ 3) :
    IsSmoothPairRep j β (S.spacing j / S.spacing i) s 0 q u B F := by
  have h₀ := S.spacing_pos 0
  have hi := S.spacing_pos i
  have hj := S.spacing_pos j
  have hn (b) (hb : b ∈ bondsIn Q) := (le_div_iff₀' hi).2 (hA.A_le b hb)
  have ht' : t ≤ 1 / 16 := by linarith
  have hψ' (x) (hx : x ∈ Q) (z) (hz : z ∈ Q) :=
    hψ.norm_sub_le_of_holder (fun _ h ↦ h) hQ ha ht' hU he hn hβ le_rfl hx hz
  have hd' : d ≤ s := by linarith
  refine
    { A_mem := hm
      U_eq := hw
      isFormOf := hF
      norm_A_le := ?_
      norm_grad_le := ?_
      norm_grad_sub_le := ?_
      norm_K_add_norm_ψ_le := ?_
      norm_ψ_le := ?_
      norm_K_sub_add_norm_ψ_sub_le := ?_
      norm_ψ_sub_le := ?_
      norm_p_le := ?_ }
  · intro b hb
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hi).2 (hB.A_le b hb)) hj.le
  · intro x μ ν hx
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (sq_pos_of_pos hi)).2
      (hB.grad_le x μ ν hx)) (sq_nonneg _)
  · intro x z μ ν hx hz
    rw [holder_scale hi, Real.rpow_zero, mul_one, two_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (sq_nonneg _)
    · exact (le_div_iff₀' (sq_pos_of_pos hi)).2 (hB.grad_le z μ ν hz)
    · exact (le_div_iff₀' (sq_pos_of_pos hi)).2 (hB.grad_le x μ ν hx)
  · intro x μ ν hx y hy
    rw [← mul_add, div_pow, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((add_le_add ((hK μ ν).norm_le x hx)
      (hψ.norm_le y hy)).trans ?_) (sq_nonneg _)
    rw [← add_div, ← two_mul]
    exact div_le_div_of_nonneg_right hs (sq_nonneg _)
  · intro x hx
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hψ.norm_le x hx).trans
      (div_le_div_of_nonneg_right hd' (sq_nonneg _))) (sq_nonneg _)
  · intro x z μ ν hx hz
    have h := (hK μ ν).norm_sub_le_of_holder (fun _ h ↦ (plaqCorners_subset_iff.1 h).1) hQ ha ht'
      hU he hn hβ le_rfl hx hz
    rw [← mul_add, holder_scale hi]
    refine mul_le_mul_of_nonneg_left ((add_le_add h (hψ' x (hx (mem_plaqCorners_self _ _ _))
      z (hz (mem_plaqCorners_self _ _ _)))).trans ?_) (sq_nonneg _)
    rw [← add_mul, ← mul_add, ← add_div, ← two_mul]
    gcongr
  · intro x hx z hz
    rw [holder_scale hi]
    exact mul_le_mul_of_nonneg_left ((hψ' x hx z hz).trans (by gcongr)) (sq_nonneg _)
  · intro b hb
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hp b hb).trans
      (div_le_div_of_nonneg_right hs (by positivity))) (by positivity)

/-- The forms in the gauge of the smooth base, with the change of the two
derivatives of (E4) absorbed in the remainder, as in `lem:base-smooth`. -/
def forms (u : Site S.size → G.carrier) (q : PairOn N Q) (F : SecondEntryForms N S.size) :=
  (F.gauge fun x ↦ u x).withConfig (S.spacing 0 : ℂ) 1 Q (q.gauge fun x ↦ u x).J

/-- **Core `prop:lower-scale-chain`, case (c)**. Take the product logarithm
in the fixed gauge of the smooth base. The two radii enter separately, via
`secondMoveSize`. No positive exponent on the gradient of the move is required. -/
theorem rep [NeZero N] (hG : G.LieInput) {F₀ : SecondEntryForms N S.size}
    (H : SecondMove G U i β r d q B F)
    (hQ : IsGeodesicallyConvexAt Q (S.spacing i)) (hi : 1 ≤ i)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 32)) (hr : 0 ≤ r) (hr' : (1 + 8 * t) * r ≤ 1 / 8)
    (hd : 0 ≤ d) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hs : secondMoveSize t r d ≤ s)
    (hU : ∀ b ∈ bondsIn Q, U b.1 b.2 ∈ G.carrier)
    (hbase : IsSmoothPairRep j β (S.spacing j / S.spacing i) t β'
      (PairOn.ofCurrent (S.spacing 0 : ℂ) hG Q U) u A F₀) :
    IsSmoothPairRep j β (S.spacing j / S.spacing i) s 0 q u
      (movedForm (S.spacing 0) (AdF1 (fun x ↦ u x) B) A) (forms u q F) := by
  have h₀ := S.spacing_pos 0
  have ha : 3 * S.spacing 0 ≤ S.spacing i := by
    refine le_trans ?_ (S.spacing_monotone hi)
    rw [S.spacing_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.three_le_L) h₀.le
  let v := fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)
  have hv : ∀ b ∈ bondsIn Q, U.gauge v b.1 b.2 ∈ G.carrier := fun b hb ↦
    G.carrier.mul_mem (G.carrier.mul_mem (u _).2 (hU b hb)) (G.carrier.inv_mem (u _).2)
  have he : ∀ b ∈ bondsIn Q, U.gauge v b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2) :=
    fun b hb ↦ hbase.U_eq ⟨b, hb⟩
  have hA : IsFieldOfSize S 1 Q i t A := by
    have hj := S.spacing_pos j
    constructor
    · intro b hb
      have h := hbase.norm_A_le b hb
      rw [div_mul_eq_mul_div, mul_div_assoc] at h
      exact (le_div_iff₀' (S.spacing_pos i)).1 (le_of_mul_le_mul_left h hj)
    · intro x μ ν hx
      have h := hbase.norm_grad_le x μ ν hx
      rw [div_pow, div_mul_eq_mul_div, mul_div_assoc] at h
      exact (le_div_iff₀' (sq_pos_of_pos (S.spacing_pos i))).1
        (le_of_mul_le_mul_left h (sq_pos_of_pos hj))
  have hB : IsFieldOfSize S (U.gauge v) Q i r (AdF1 v B) := by
    constructor
    · intro b hb
      rw [AdF1, G.opNorm_Ad (u _).2]
      exact H.field.A_le b hb
    · intro x μ ν hx
      change S.spacing i ^ 2 * ‖Dfw _ (U.gauge v) μ (AdF0 v (B ν)) x‖ ≤ r
      rw [Dfw_gauge, AdF0, G.opNorm_Ad (u _).2]
      exact H.field.grad_le x μ ν hx
  have hP := plain_field ht hr he hA hB
  have hlog := hP.movedForm hA (fun _ _ ↦ G.carrier.one_mem) hr' (by linarith [ht.2])
  have hF := H.entry.gauge (u := v) (fun x _ ↦ (u x).2)
  have hsize := H.size.gauge u
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hs
  refine pack hQ ha ht.2 hβ hd h₂ hv he hA ?_ ?_ (hlog.mono_const (by linarith))
    (hF.withConfig hG (fun b hb ↦ by
      rw [he b hb]
      exact expU_I_mul_smul_mem_complexified hG _ (hbase.A_mem b hb))
      (fun _ _ ↦ G.complexified.one_mem)) hsize.K hsize.ψ
    (plain_remainder ht hd he hA hF hsize)
  · intro b hb
    let V := G.lieCSubmodule hG
    refine V.smul_mem _ (psi_mem_lieC hG
      (V.smul_mem _ (GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (H.mem b hb)))
      (V.smul_mem _ (hbase.A_mem b hb)) ?_ ?_)
    · rw [norm_smul, norm_real, Real.norm_of_nonneg h₀.le]
      exact (hP.spacing_zero_mul_norm_le b hb).trans_lt (by linarith)
    · rw [norm_smul, norm_real, Real.norm_of_nonneg h₀.le]
      exact (hA.spacing_zero_mul_norm_le b hb).trans_lt (by linarith [ht.2])
  · intro b
    rw [PairOn.gauge_U, H.cfg]
    change (expMul (S.spacing 0 : ℂ) B U).gauge v b.1.1 b.1.2 = _
    rw [← DirectAction.expMul_gauge', expMul, he b.1 b.2]
    exact (expU_inv_smul_psi h₀
      ((hP.spacing_zero_mul_norm_le b.1 b.2).trans_lt (by linarith))
      ((hA.spacing_zero_mul_norm_le b.1 b.2).trans_lt (by linarith [ht.2]))).symm

end SecondMove

end CoreLean.WilsonLoop

end
