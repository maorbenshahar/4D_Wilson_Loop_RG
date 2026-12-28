module

public import CoreLean.WilsonLoop.Core.LayerLift

/-!
# The curl of a lifted form

The lift `𝓛` of Core `def:chain-fields` puts a `1`-form of `T^{(j+1)}` on the faces between the
blocks.  Along a face it is constant up to the transports, so its curl is concentrated on the
plaquettes at the corners, where two faces meet, and is there the curl of the form.  The proof of
Core `lem:cut-source-size` writes this as

`D_X𝓛 = 𝓛₂D_{M(X)} + 𝒫`,

where `𝓛₂` "is `L²` times inverse mean transport on the corner plaquettes and zero elsewhere", and
`𝒫` is small for a slowly varying `X`.  This file defines `𝓛₂` and `𝒫`, computes both sides at the
points of the blocks, and shows that `𝒫` is covariant.  Its estimate is in `Core/LiftOneScale.lean`.

## Main definitions

* `CoreLean.MultiscaleAverages.cornerLift`: the map `𝓛₂` of the `2`-forms.
* `CoreLean.MultiscaleAverages.liftCurlDefect`: the map `𝒫 = D_X𝓛 - 𝓛₂D_{M(X)}`, with the spacing
  `a` of the finer lattice.

## Main statements

* `CoreLean.MultiscaleAverages.bijective_blockSite`: the blocks tile the lattice.
* `CoreLean.MultiscaleAverages.stepLift_apply_ofs`,
  `CoreLean.MultiscaleAverages.cornerLift_apply_ofs`: the values of `𝓛C` and `𝓛₂K` at the points of
  the blocks.
* `CoreLean.MultiscaleAverages.liftCurlDefect_gauge_apply`: `𝒫` is covariant, also under complex
  gauge transformations, where the transports are.

## References

* Core `lem:cut-source-size`, `def:chain-fields`, `prop:relative-average`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace MultiscaleAverages

open LatticePaths BlockPaths AxialReference RelativeAverage

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The sites of the blocks -/

/-- The sites of the blocks agree only if the blocks and the points of the block do. -/
theorem ofs_up_offP_eq_iff (hj : j < k) {y y' : Site (nn h m k (j + 1))} {p p' : Pts h} :
    ofs (up h m k j y) (offP h p) = ofs (up h m k j y') (offP h p') ↔ y = y' ∧ p = p' := by
  rw [ofs_up_eq_ofs_up_iff hj fun σ ↦ ?_]
  · exact and_congr_right fun _ ↦ ⟨fun e ↦ offP_inj h e, fun e ↦ by rw [e]⟩
  · have h1 := offP_inM h p σ
    have h2 := offP_inM h p' σ
    rw [abs_lt]
    push_cast
    constructor <;> omega

/-- **The blocks tile the lattice**: every site of `T^{(j)}` is `Ly + p` for one site `y` of
`T^{(j+1)}` and one point `p` of the block. -/
theorem bijective_blockSite (hj : j < k) : Function.Bijective
    fun q : Site (nn h m k (j + 1)) × Pts h ↦ ofs (up h m k j q.1) (offP h q.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun q q' e ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (ofs_up_offP_eq_iff hj).1 e
    exact Prod.ext h1 h2
  · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, nn_succ h m k j hj, mul_pow]
    exact mul_comm _ _

/-- **The neighbours of a point of a block**: the site after `Ly + p` in the direction `μ` lies in
the same block, or, if `p` lies in the last layer, in the next one, with the same transverse
offsets. -/
theorem exists_ofs_up_offP_add_unit (hj : j < k) (y : Site (nn h m k (j + 1))) (p : Pts h)
    (μ : Fin 4) : ∃ p' : Pts h, (∀ σ ≠ μ, offP h p' σ = offP h p σ) ∧
      ofs (up h m k j y) (offP h p) + unit _ μ =
        ofs (up h m k j (if offP h p μ = h then y + unit _ μ else y)) (offP h p') := by
  have hp := offP_inM h p
  split_ifs with hμ
  · obtain ⟨p', hp'⟩ := offP_surj h (v := Function.update (offP h p) μ (-h)) fun σ ↦ by
      have := hp σ
      by_cases hσ : σ = μ
      · subst hσ
        rw [Function.update_self]
        omega
      · rwa [Function.update_of_ne hσ]
    refine ⟨p', fun σ hσ ↦ by rw [hp', Function.update_of_ne hσ], ?_⟩
    rw [hp', ← faceSite_add_unit hj, faceSite, ← hμ, Function.update_eq_self]
  · obtain ⟨p', hp'⟩ := offP_surj h (v := offP h p + Pi.single μ 1) fun σ ↦ by
      have := hp σ
      rw [Pi.add_apply]
      by_cases hσ : σ = μ
      · subst hσ
        rw [Pi.single_eq_same]
        omega
      · rwa [Pi.single_eq_of_ne hσ, add_zero]
    refine ⟨p', fun σ hσ ↦ by rw [hp', Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero], ?_⟩
    rw [hp', ofs_add_single, one_zsmul]

/-! ### The values of the lift -/

/-- **The values of `𝓛(V)C` at the points of a block**: `L Ad_{V(y, x)}⁻¹(Q^{pl}𝓛⁰)⁻¹C_ν(y)` in the
last layer in the direction `ν`, and `0` elsewhere. -/
theorem stepLift_apply_ofs (hj : j < k) (V : Config N (nn h m k j))
    (C : Form1 N (nn h m k (j + 1))) (ν : Fin 4) (y : Site (nn h m k (j + 1))) (p : Pts h) :
    stepLift h m k j V C ν (ofs (up h m k j y) (offP h p)) = if offP h p ν = h then
      ((2 * h + 1 : ℕ) : ℂ) • Ad (trans V (up h m k j y) h p)⁻¹
        (Ring.inverse (faceMean V (up h m k j y) ν h) (C ν y)) else 0 := by
  simp only [stepLift_apply, Finset.sum_apply, faceLift, LinearMap.comp_apply, faceLift₀_apply,
    Prod.mk.injEq, ofs_up_offP_eq_iff hj]
  rw [Finset.sum_eq_single_of_mem ν (Finset.mem_univ _) fun κ _ hκ ↦ by simp [hκ.symm],
    Finset.sum_eq_single_of_mem y (Finset.mem_univ _) fun y' _ hy' ↦ by simp [hy'.symm]]
  simp only [true_and, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ]

variable (h m k) in
/-- **The map `𝓛₂`** (Core, the proof of `lem:cut-source-size`): a `2`-form of `T^{(j+1)}` on the
corner plaquettes of the blocks, `L² Ad_{V(y, x)}⁻¹ K_{μν}(y)` at the points `x` of the block of `y`
in the last layers in the directions `μ` and `ν`, and `0` elsewhere. -/
def cornerLift (j : ℕ) (V : Config N (nn h m k j)) :
    Form2 N (nn h m k (j + 1)) →ₗ[ℂ] Form2 N (nn h m k j) :=
  ∑ y, ∑ p : Pts h, LinearMap.pi fun μ ↦ LinearMap.pi fun ν ↦
    if offP h p μ = h ∧ offP h p ν = h then ((2 * h + 1 : ℕ) : ℂ) ^ 2 •
      LinearMap.single ℂ (fun _ ↦ Mat) (ofs (up h m k j y) (offP h p)) ∘ₗ
        (AdL (trans V (up h m k j y) h p)⁻¹).toLinearMap ∘ₗ LinearMap.proj y ∘ₗ
          LinearMap.proj ν ∘ₗ LinearMap.proj μ else 0

/-- The values of `𝓛₂(V)K` at the points of a block. -/
theorem cornerLift_apply_ofs (hj : j < k) (V : Config N (nn h m k j))
    (K : Form2 N (nn h m k (j + 1))) (μ ν : Fin 4) (y : Site (nn h m k (j + 1))) (p : Pts h) :
    cornerLift h m k j V K μ ν (ofs (up h m k j y) (offP h p)) =
      if offP h p μ = h ∧ offP h p ν = h then ((2 * h + 1 : ℕ) : ℂ) ^ 2 •
        Ad (trans V (up h m k j y) h p)⁻¹ (K μ ν y) else 0 := by
  have key {y' : Site (nn h m k (j + 1))} {p' : Pts h} (hne : ¬(y = y' ∧ p = p')) (Z : Mat) :
      (Pi.single (ofs (up h m k j y') (offP h p')) Z : Site (nn h m k j) → Mat)
        (ofs (up h m k j y) (offP h p)) = 0 :=
    Pi.single_eq_of_ne (fun e ↦ hne ((ofs_up_offP_eq_iff hj).1 e)) _
  simp only [cornerLift, LinearMap.sum_apply, Finset.sum_apply, LinearMap.pi_apply]
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) fun y' _ hy' ↦
      Finset.sum_eq_zero fun p' _ ↦ ?_,
    Finset.sum_eq_single_of_mem p (Finset.mem_univ _) fun p' _ hp' ↦ ?_]
  · split_ifs <;> simp
  · split_ifs
    · simp [key fun e ↦ hp' e.2.symm]
    · rfl
  · split_ifs
    · simp [key fun e ↦ hy' e.1.symm]
    · rfl

variable (h m k) in
/-- **The defect `𝒫 = D_X𝓛 - 𝓛₂D_{M(X)}`** (Core, the proof of `lem:cut-source-size`), with the
differences of `T^{(j)}` at the spacing `a`, and those of `T^{(j+1)}` at `La`. -/
def liftCurlDefect (a : ℂ) (j : ℕ) (V : Config N (nn h m k j)) (C : Form1 N (nn h m k (j + 1))) :
    Form2 N (nn h m k j) :=
  D1 a V (stepLift h m k j V C) - cornerLift h m k j V
    (D1 (((2 * h + 1 : ℕ) : ℂ) * a) (Mcfg h m k (fun _ ↦ True) logM j V) C)

/-! ### Covariance -/

section Gauge

variable {V : Config N (nn h m k j)} {u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The lift is covariant** at the points of the blocks where the transports are. -/
theorem stepLift_gauge_apply (hj : j < k) {y : Site (nn h m k (j + 1))}
    (hu : IsTransCovariantAt V u (up h m k j y) h) (C : Form1 N (nn h m k (j + 1))) (ν : Fin 4)
    (p : Pts h) : stepLift h m k j (V.gauge u) (AdF1 (u ∘ up h m k j) C) ν
        (ofs (up h m k j y) (offP h p)) =
      Ad (u (ofs (up h m k j y) (offP h p)))
        (stepLift h m k j V C ν (ofs (up h m k j y) (offP h p))) := by
  have hn := four_mul_add_two_le_nn h m k j hj
  have h1 := congrFun (congrFun (faceLift_gauge (μ := ν) hu hn (C ν y)) ν)
    (ofs (up h m k j y) (offP h p))
  have key (V' : Config N (nn h m k j)) (C' : Form1 N (nn h m k (j + 1))) :
      stepLift h m k j V' C' ν (ofs (up h m k j y) (offP h p)) =
        faceLift V' (up h m k j y) ν h (C' ν y) ν (ofs (up h m k j y) (offP h p)) := by
    rw [stepLift_apply_ofs hj, faceLift, LinearMap.comp_apply, faceLift₀_apply]
    simp [ofs_up_offP_eq_iff hj, Finset.sum_ite_eq, Finset.mem_filter]
  rw [key, key]
  exact h1

/-- **`𝓛₂` is covariant** at the points of the blocks where the transports are. -/
theorem cornerLift_gauge_apply (hj : j < k) {y : Site (nn h m k (j + 1))}
    (hu : IsTransCovariantAt V u (up h m k j y) h) (K : Form2 N (nn h m k (j + 1))) (μ ν : Fin 4)
    (p : Pts h) : cornerLift h m k j (V.gauge u) (AdF2 (u ∘ up h m k j) K) μ ν
        (ofs (up h m k j y) (offP h p)) =
      Ad (u (ofs (up h m k j y) (offP h p)))
        (cornerLift h m k j V K μ ν (ofs (up h m k j y) (offP h p))) := by
  rw [cornerLift_apply_ofs hj, cornerLift_apply_ofs hj]
  split_ifs
  · rw [hu p, Ad_smul]
    congr 1
    simp only [AdF2, Function.comp_apply]
    rw [← Ad_mul, ← Ad_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel_right]
  · exact (map_zero (AdL _)).symm

/-- **`𝒫` is covariant** at the plaquettes at the points of the block of `y`, where the transports
of this block and of the next ones in the directions of the plaquette are. -/
theorem liftCurlDefect_gauge_apply (hj : j < k) {y : Site (nn h m k (j + 1))} {μ ν : Fin 4}
    (hu : IsTransCovariantAt V u (up h m k j y) h)
    (hμ : IsTransCovariantAt V u (up h m k j (y + unit _ μ)) h)
    (hν : IsTransCovariantAt V u (up h m k j (y + unit _ ν)) h) (a : ℂ)
    (C : Form1 N (nn h m k (j + 1))) (p : Pts h) :
    liftCurlDefect h m k a j (V.gauge u) (AdF1 (u ∘ up h m k j) C) μ ν
        (ofs (up h m k j y) (offP h p)) =
      Ad (u (ofs (up h m k j y) (offP h p)))
        (liftCurlDefect h m k a j V C μ ν (ofs (up h m k j y) (offP h p))) := by
  have hnext {κ : Fin 4} (hκ : IsTransCovariantAt V u (up h m k j (y + unit _ κ)) h) (ρ : Fin 4) :
      stepLift h m k j (V.gauge u) (AdF1 (u ∘ up h m k j) C) ρ
          (ofs (up h m k j y) (offP h p) + unit _ κ) =
        AdF1 u (stepLift h m k j V C) ρ (ofs (up h m k j y) (offP h p) + unit _ κ) := by
    obtain ⟨p', -, e⟩ := exists_ofs_up_offP_add_unit hj y p κ
    rw [e]
    refine stepLift_gauge_apply hj ?_ C ρ p'
    split_ifs
    exacts [hκ, hu]
  have h1 : D1 a (V.gauge u) (stepLift h m k j (V.gauge u) (AdF1 (u ∘ up h m k j) C)) μ ν
        (ofs (up h m k j y) (offP h p)) =
      D1 a (V.gauge u) (AdF1 u (stepLift h m k j V C)) μ ν (ofs (up h m k j y) (offP h p)) := by
    simp only [D1, Dfw]
    rw [hnext hμ ν, hnext hν μ, stepLift_gauge_apply hj hu, stepLift_gauge_apply hj hu]
    rfl
  simp only [liftCurlDefect, Pi.sub_apply, Ad_sub]
  rw [h1, D1_gauge, SFCov.Mcfg_gauge h m k j hj, D1_gauge, cornerLift_gauge_apply hj hu]
  rfl

end Gauge

end MultiscaleAverages

end CoreLean
