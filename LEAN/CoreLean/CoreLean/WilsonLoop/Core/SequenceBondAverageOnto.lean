import CoreLean.WilsonLoop.Core.FaceSpread
import CoreLean.WilsonLoop.Core.SequenceLayerSlopes
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiUnitriangular

/-!
# The average `Q(1)` of a sequence is onto

For a sequence of domains `𝕋 = Ω_0 ⊇ Ω_1 ⊇ ⋯ ⊇ Ω_k ⊇ Ω_{k+1} = ∅` (Core `def:sequence`), the
average `Q(1)` at the trivial configuration maps the `1`-forms of the fine lattice onto the
functions on the positive bonds of the layers `Γ_j` (Core `def:operators`(i), `eq:layers`), for a
logarithm with `log 1 = 0`.  The bonds of a layer `Γ_j` lie in `T^{(j)}`, and `(QA)(c)` is the
composite average `Q_j(1)A` at `c` (`eq:composite-linear-part`).

The straight paths of adjacent bonds of `T^{(j)}` in one direction share fine bonds, so no
blockwise right inverse of `Q(1)` is at hand.  The proof (ours, not in the sources) uses the *face
spread* of `FaceSpread.lean`, a right inverse of one step `L² Q(1)`: the composite spread
`spreadComp j` from `T^{(j)}` to `T^{(0)}` is a right inverse of `Q_j(1)`
(`MultiscaleAverages.Qcomp_one_spreadComp`).  Let `E_c X` be the composite spread of the form `X`
at the bond `c` of `T^{(j)}`.  Then `(Q E_c X)(b)` is

* `X` at `b = c`, and `0` at the other bonds `b` of the layer `Γ_j`: `Q_j E_c X` is `X` at `c`;
* `0` at the bonds `b` of the layers `Γ_i`, `i < j`: the spread of `c` lies on the bonds of
  `T^{(i)}` with an end in `Ω_{i+1}` (`SupportMeets`, `supportMeets_Qcomp_one_spreadComp`), since
  `c` has an end in `Ω_j` and `Ω_j ⊆ Ω_{i+1}` is a union of blocks; a bond of `Γ_i` has both
  ends outside `Ω_{i+1}`.

So `Q ∘ Σ_c E_c` is the identity plus a map that raises the scale of the layers, which is
nilpotent (`LinearMap.surjective_of_unitriangular`), and `Q(1)` is onto for every sequence of
domains, with any number of layers.

## Main definitions

* `CoreLean.MultiscaleAverages.spreadComp`: the composite face spread from `T^{(j)}` to `T^{(0)}`.
* `CoreLean.SequenceAverages.SupportMeets`: a `1`-form of `T^{(j)}` vanishes at the bonds with no
  end in a set `W` of the torus.
* `CoreLean.SequenceAverages.layerLift`: the spread `E_c` of a value at a bond `c` of the layers.

## Main statements

* `CoreLean.MultiscaleAverages.Qcomp_one_spreadComp`: `Q_j(1) ∘ spreadComp j = 1`.
* `CoreLean.SequenceAverages.supportMeets_Qcomp_one_spreadComp`: the spread of a form at the bonds
  of `T^{(j)}` with an end in `Ω_j`, read on `T^{(i)}`, `i < j`, lies on the bonds with an end in
  `Ω_{i+1}`.
* `CoreLean.SequenceAverages.Qseq_one_layerLift`: `(Q(1) E_c X)(b) = δ_{bc}X` for `j(b) ≤ j(c)`.
* `CoreLean.SequenceAverages.surjective_Qseq_one`: **`Q(1)` is onto.**

## References

* Core `def:sequence`, `eq:layers`, `def:operators`(i), `eq:composite-linear-part`,
  `prop:relative-average`(v); the ontoness is used for the invertibility of `QG(1)Q^*` in
  `thm:landau-operators`(iv) and Supplement `S-prop:current-terms`(c).
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SeqDom SequenceIndex LatticePaths BlockPaths AxialReference RetainedGauge
  RetainedInteriorStraddling

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **The bond of a face site leaves the block**: for `j < k`, the next site
`Ly + p_⊥ + h e_μ + e_μ` after the face site of `B(Ly)` is the site `L(y + e_μ) + p_⊥ - h e_μ` of
the next block. -/
theorem faceSite_add_unit (hj : j < k) (μ : Fin 4) (y : Site (nn h m k (j + 1))) (p : Pts h) :
    faceSite h m k j μ y p + unit _ μ =
      ofs (up h m k j (y + unit _ μ)) (Function.update (offP h p) μ (-h)) := by
  rw [faceSite, ← RegularAverages.ofs1, ← SFCov.ofs_up_single h m k j hj, ofs_ofs]
  congr 1
  funext σ
  by_cases hσ : σ = μ
  · subst hσ
    simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
    push_cast
    ring
  · simp [Function.update_of_ne hσ, Pi.single_eq_of_ne hσ]

/-- The face spread `faceSpread C` is nonzero only on the face sites `Ly + p_⊥ + h e_μ` of the
blocks of the bonds `(y, μ)` at which `C` is nonzero. -/
theorem exists_faceSite_of_faceSpread_ne_zero {C : Form1 N (nn h m k (j + 1))} {μ : Fin 4}
    {s : Site (nn h m k j)} (hs : faceSpread h m k j C μ s ≠ 0) :
    ∃ y p, s = faceSite h m k j μ y p ∧ C μ y ≠ 0 := by
  by_contra H
  push Not at H
  refine hs ?_
  rw [faceSpread_apply]
  refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_))
  split_ifs with e
  exacts [H y p e, rfl]

variable (h m k) in
/-- **The composite face spread** from `T^{(j)}` to `T^{(0)}`: `spreadComp 0 = 1` and
`spreadComp (j + 1) = spreadComp j ∘ L² faceSpread`, a right inverse of the composite average
`Q_j(1)` (`Qcomp_one_spreadComp`; our construction, not in the sources). -/
def spreadComp : ∀ j, Form1 N (nn h m k j) →ₗ[ℂ] Form1 N (nn h m k 0)
  | 0 => LinearMap.id
  | j + 1 => spreadComp j ∘ₗ ((((2 * h + 1 : ℕ) : ℂ) ^ 2) • faceSpread h m k j)

@[simp]
theorem spreadComp_zero : spreadComp (N := N) h m k 0 = LinearMap.id := rfl

theorem spreadComp_succ (j : ℕ) : spreadComp (N := N) h m k (j + 1) =
    spreadComp h m k j ∘ₗ ((((2 * h + 1 : ℕ) : ℂ) ^ 2) • faceSpread h m k j) := rfl

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The composite face spread is a right inverse of the composite average at the trivial
configuration** (Core `eq:composite-linear-part`, `prop:relative-average`(v)): for a logarithm
with `log 1 = 0` and `j ≤ k`, `Q_j(1)(spreadComp j C) = C`, by `L² Q(1) ∘ faceSpread = 1` at each
step (`Qstep_one_faceSpread`). -/
theorem Qcomp_one_spreadComp (hlog : log 1 = 0) :
    ∀ j ≤ k, ∀ C : Form1 N (nn h m k j), Qcomp h m k inN log 1 j (spreadComp h m k j C) = C
  | 0, _, _ => rfl
  | j + 1, hj, C => by
    rw [Qcomp_succ, LinearMap.comp_apply, spreadComp_succ, LinearMap.comp_apply,
      Qcomp_one_spreadComp hlog j (by omega), Mpow_one hlog, LinearMap.smul_apply, map_smul,
      Qstep_one_faceSpread (by omega)]

end MultiscaleAverages

namespace SequenceAverages

open MultiscaleAverages

variable (S : SeqDom)

/-- **A `1`-form of `T^{(j)}` carried by the bonds with an end in `W`**: `F_μ(x) ≠ 0` only if
the point `x` or `x + e_μ` of the torus lies in `W`.  For `W = Ω_{j+1}`, such a form vanishes on
the bonds of the layer `Γ_j` (Core `eq:layers`). -/
def SupportMeets (j : ℕ) (W : Set (Tor (ellT S.L S.mT)))
    (F : Form1 N (nn (hS S) S.mT S.k j)) : Prop :=
  ∀ μ x, F μ x ≠ 0 → levelPoint S j x ∈ W ∨ levelPoint S j (x + unit _ μ) ∈ W

variable {S}

/-- A form carried by the bonds with an end in `W` is carried by those with an end in `W' ⊇ W`. -/
theorem SupportMeets.mono {j : ℕ} {W W' : Set (Tor (ellT S.L S.mT))}
    {F : Form1 N (nn (hS S) S.mT S.k j)} (hF : SupportMeets S j W F) (hW : W ⊆ W') :
    SupportMeets S j W' F :=
  fun μ x hx ↦ (hF μ x hx).imp (@hW _) (@hW _)

/-- A multiple of a form carried by the bonds with an end in `W` is carried by them. -/
theorem SupportMeets.smul {j : ℕ} {W : Set (Tor (ellT S.L S.mT))}
    {F : Form1 N (nn (hS S) S.mT S.k j)} (hF : SupportMeets S j W F) (a : ℂ) :
    SupportMeets S j W (a • F) :=
  fun μ x hx ↦ hF μ x (right_ne_zero_of_smul (show a • F μ x ≠ 0 from hx))

/-- **The face spread of a form carried by the bonds with an end in `Ω_{j+1}` is carried by the
bonds of `T^{(j)}` with an end in `Ω_{j+1}`**, for `j < k`: the bond of a face site `x` of the
block `B(Ly)` joins it to `B(L(y + e_μ))` (`faceSite_add_unit`), and a block lies in `Ω_{j+1}` or
outside it, as its centre does (`RetainedGauge.levelPoint_ofs_up_mem_Ω_succ_iff`). -/
theorem SupportMeets.faceSpread {j : ℕ} (hj : j < S.k)
    {F : Form1 N (nn (hS S) S.mT S.k (j + 1))} (hF : SupportMeets S (j + 1) (S.Ω (j + 1)) F) :
    SupportMeets S j (S.Ω (j + 1)) (faceSpread (hS S) S.mT S.k j F) := by
  intro μ x hx
  obtain ⟨y, p, rfl, hy⟩ := exists_faceSite_of_faceSpread_ne_zero hx
  have hd (a : ℤ) (ha : -(hS S : ℤ) ≤ a ∧ a ≤ hS S) :
      InM (hS S) (Function.update (offP (hS S) p) μ a) := fun σ ↦ by
    by_cases hσ : σ = μ
    · subst hσ
      simpa only [Function.update_self] using ha
    · simpa only [Function.update_of_ne hσ] using offP_inM _ p σ
  rw [faceSite_add_unit hj, faceSite,
    levelPoint_ofs_up_mem_Ω_succ_iff S hj _ (hd _ ⟨by omega, le_rfl⟩),
    levelPoint_ofs_up_mem_Ω_succ_iff S hj _ (hd _ ⟨le_rfl, by omega⟩)]
  exact hF μ y hy

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The spread of a form at the bonds with an end in `Ω_j`, read on a finer level, lies on the
bonds with an end in the next domain**: for a logarithm with `log 1 = 0`, `j ≤ k`, a form `C` of
`T^{(j)}` carried by the bonds with an end in `Ω_j`, and `i < j`, the form
`Q_i(1)(spreadComp j C)` of `T^{(i)}` is carried by the bonds with an end in `Ω_{i+1}`.  By
induction on `j`: `spreadComp (j + 1) C = spreadComp j C'` with `C' = L² faceSpread C`, carried by
the bonds with an end in `Ω_{j+1} ⊆ Ω_j` (`SupportMeets.faceSpread`), and `Q_j(1)` inverts
`spreadComp j` (`Qcomp_one_spreadComp`). -/
theorem supportMeets_Qcomp_one_spreadComp (hlog : log 1 = 0) :
    ∀ j ≤ S.k, ∀ C : Form1 N (nn (hS S) S.mT S.k j), SupportMeets S j (S.Ω j) C →
      ∀ i < j, SupportMeets S i (S.Ω (i + 1))
        (Qcomp (hS S) S.mT S.k inN log 1 i (spreadComp (hS S) S.mT S.k j C))
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | j + 1, hj, C, hC, i, hi => by
    have hC' := (hC.faceSpread (by omega)).smul (((2 * hS S + 1 : ℕ) : ℂ) ^ 2)
    rw [spreadComp_succ, LinearMap.comp_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact supportMeets_Qcomp_one_spreadComp hlog j (by omega) _ (hC'.mono (S.Ω_succ j)) i hi
    · rwa [Qcomp_one_spreadComp hlog i (by omega)]

variable (S) in
/-- The `1`-form of `T^{(j)}` with the value `X` at a positive bond `c` of the layer `Γ_j` and `0`
elsewhere, `j` the scale of `c`. -/
def bondSingle (c : LBond S) : Mat →ₗ[ℂ] Form1 N (nn (hS S) S.mT S.k c.1.1) :=
  LinearMap.single ℂ (fun _ ↦ Site (nn (hS S) S.mT S.k c.1.1) → Mat) c.1.2.2 ∘ₗ
    LinearMap.single ℂ (fun _ ↦ Mat) (crd S c.1.1 c.1.2.1)

/-- `bondSingle S c X` is `X` at the bond `c` and `0` elsewhere. -/
theorem bondSingle_apply (c : LBond S) (X : Mat) (μ : Fin 4)
    (x : Site (nn (hS S) S.mT S.k c.1.1)) :
    bondSingle S c X μ x =
      (Pi.single c.1.2.2 (Pi.single (crd S c.1.1 c.1.2.1) X : Site _ → Mat) : Form1 N _) μ x :=
  rfl

/-- **The form at a bond of the layer `Γ_j` is carried by the bonds with an end in `Ω_j`**: a bond
of `Γ_j` has an end in `Ω_j` (Core `eq:layers`). -/
theorem supportMeets_bondSingle (c : LBond S) (X : Mat) :
    SupportMeets S c.1.1 (S.Ω c.1.1) (bondSingle S c X) := by
  intro ν x hx
  rw [bondSingle_apply] at hx
  obtain rfl : ν = c.1.2.2 := by
    by_contra hν
    exact hx (by rw [Pi.single_eq_of_ne hν, Pi.zero_apply])
  obtain rfl : x = crd S c.1.1 c.1.2.1 := by
    by_contra hx'
    exact hx (by rw [Pi.single_eq_same, Pi.single_eq_of_ne hx'])
  rw [levelPoint_step S c.2.1, levelPoint_crd S c.2.1 c.2.2.1]
  exact c.2.2.2.1

variable (S) in
/-- **The spread of a value at a bond of the layers**: the composite face spread `E_c X` of the
form of `T^{(j)}` with the value `X` at the bond `c` of the layer `Γ_j` (`bondSingle`). -/
def layerLift (c : LBond S) : Mat →ₗ[ℂ] Form1 N (N0 S) :=
  spreadComp (hS S) S.mT S.k c.1.1 ∘ₗ bondSingle S c

/-- **`Q(1)` of the spread of a value at a bond `c` of the layers is that value at `c`, and `0` at
the other bonds of the layers of scales at most that of `c`** (Core `def:operators`(i),
`eq:layers`), for a logarithm with `log 1 = 0`: on `Γ_{j(c)}`, `Q_{j(c)}(1)` inverts the spread
(`Qcomp_one_spreadComp`) and the points of `T^{(j)}` have distinct coordinates; on `Γ_i`,
`i < j(c)`, the spread is carried by the bonds with an end in `Ω_{i+1}`
(`supportMeets_Qcomp_one_spreadComp`), and the bonds of `Γ_i` have no end there. -/
theorem Qseq_one_layerLift [DecidableEq (LBond S)] (hlog : log 1 = 0) (b c : LBond S) (X : Mat)
    (hbc : b.scale ≤ c.scale) :
    Qseq S inN log 1 (layerLift S c X) b = (Pi.single c X : LBond S → Mat) b := by
  rw [Qseq_apply, layerLift, LinearMap.comp_apply]
  rcases hbc.lt_or_eq with hlt | heq
  · rw [Pi.single_eq_of_ne (fun e ↦ hlt.ne (by rw [e]))]
    by_contra hne
    have hlt' : b.1.1 < c.1.1 := hlt
    rcases supportMeets_Qcomp_one_spreadComp hlog c.1.1 c.2.1 _ (supportMeets_bondSingle c X) _
      hlt' _ _ hne with h | h
    · rw [levelPoint_crd S b.2.1 b.2.2.1] at h
      exact b.2.2.2.2.1 h
    · rw [levelPoint_step S b.2.1, levelPoint_crd S b.2.1 b.2.2.1] at h
      exact b.2.2.2.2.2 h
  · have key : ∀ i, i = c.1.1 → ∀ μ y, Qcomp (hS S) S.mT S.k inN log 1 i
        (spreadComp (hS S) S.mT S.k c.1.1 (bondSingle S c X)) μ (crd S i y) =
          bondSingle S c X μ (crd S c.1.1 y) := by
      rintro i rfl μ y
      rw [Qcomp_one_spreadComp hlog _ c.2.1]
    have heq' : b.1.1 = c.1.1 := heq
    rw [key _ heq', bondSingle_apply]
    by_cases e : b = c
    · rw [e, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne e]
    by_cases hμ : b.1.2.2 = c.1.2.2
    · rw [hμ, Pi.single_eq_same, Pi.single_eq_of_ne]
      intro hy
      have hb : b.1.2.1 ∈ S.TL c.1.1 := heq' ▸ b.2.2.1
      have := congrArg (levelPoint S c.1.1) hy
      rw [levelPoint_crd S c.2.1 hb, levelPoint_crd S c.2.1 c.2.2.1] at this
      exact e (Subtype.ext (Prod.ext heq' (Prod.ext this hμ)))
    · rw [Pi.single_eq_of_ne hμ, Pi.zero_apply]

variable (S) in
/-- **`Q(1)` of a sequence is onto** (Core `def:operators`(i); the definiteness of `QG(1)Q^*` in
`thm:landau-operators`(iv) and Supplement `S-prop:current-terms`(c) rest on it), for every
sequence of domains and a logarithm with `log 1 = 0`.  The spreads `E_c` of the values at the
bonds of the layers (`layerLift`) satisfy `(Q(1) E_c X)(b) = δ_{bc}X` for `j(b) ≤ j(c)`
(`Qseq_one_layerLift`), so that `Q(1) ∘ Σ_c E_c` is unitriangular for the scales of the layers
(`LinearMap.surjective_of_unitriangular`).  Our proof; the Core takes the ontoness for granted,
and upstream proves it for configurations with small plaquettes under `4L ≤ R L^{m_M}`
(`RetainedVariational.retained_Qseq_surjective_torus`). -/
theorem surjective_Qseq_one (hlog : log 1 = 0) : Function.Surjective (Qseq S inN log 1) := by
  classical
  exact LinearMap.surjective_of_unitriangular _ (layerLift S) LBond.scale
    fun b c X hbc ↦ Qseq_one_layerLift hlog b c X hbc

end SequenceAverages

end CoreLean
