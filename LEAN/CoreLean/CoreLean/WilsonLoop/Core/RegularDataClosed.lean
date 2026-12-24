module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.StraightAverages

/-!
# The regular data form a closed set, and the data which are averages of a field

The regularity of data on `W` with a constant `ε₁` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:regular-data`, `def:support`(ii); `CoreLean.WilsonLoop.IsRegularData`) is a finite conjunction
of bounds `|V(∂p') - 1| ≤ ε₁` on the plaquettes `p'` of the layers.  On the bonds of `p'` with no
end in `Ω_j` it reads the average `M(V_{j-1})`, which is not known to be continuous at every field,
so the regular data are not known to form a closed set of data.  They do along a family of data on
whose layers the data of the plaquettes are continuous.  This is so for the data `V_i = M^i(U)` of
the averages of one fine field `U`: there `M(V_{j-1}) = V_j` (`M^j = M ∘ M^{j-1}`), so the data of
the plaquettes are the averages themselves.  In particular the data `M^i(Q^{s*}_j V_j)` of a cube
(`def:cube-minimiser`(ii)), and of the minimiser with free data (`sec:free-data`), are continuous in
`V_j` on the layers `i ≤ j`, with no smallness of `V_j`, and the fields `V_j` with regular data form
a closed set, for every constant.

## Main statements

* `CoreLean.WilsonLoop.dataPlaqField_cubeData`: the data on the plaquettes of the data of a cube are
  these data (`dataPlaqField_averages` for the straight extension).
* `CoreLean.WilsonLoop.isClosed_setOf_isRegularData`: the parameters at which data are regular form
  a closed set, if the data on the plaquettes of the nonempty layers are continuous.
* `CoreLean.WilsonLoop.isClosed_setOf_isRegularData_cubeData`: the fields `V_j` for which the data
  of a cube are regular form a closed set, for every sequence of domains with `Ω_{j+1} = ∅`.

## References

* Core, `def:regular-data`, `def:support`(ii), `def:average`, `def:cube-minimiser` and the remark
  after it, `sec:free-data`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

section Data

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r)
  (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- **The parameters at which data are regular form a closed set** (Core, `def:regular-data`,
`def:support`(ii)), for data `d x` whose values on the plaquettes of the layers `j` with `Ω_j ≠ ∅`
are continuous in the parameter `x`; the other layers have no plaquettes.  The measurable
counterpart, which needs the measurability of the data only, is `measurableSet_isRegularData`. -/
theorem isClosed_setOf_isRegularData {X : Type*} [TopologicalSpace X] {d : X → Data G S}
    (hd : ∀ j (hj : j ≤ S.k), (D.Ω j).Nonempty →
      Continuous fun x ↦ dataPlaqField hr D (d x) j hj) (ε₁ : ℝ) :
    IsClosed {x | IsRegularData hr D W (d x) ε₁} := by
  simp only [IsRegularData, Set.ofPred_forall]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun hj ↦ isClosed_iInter fun p ↦
    isClosed_iInter fun hp ↦ isClosed_iInter fun _ ↦ ?_
  obtain ⟨x, -, hx⟩ := (D.mem_layerPlaquettes.1 hp).2.1
  exact isClosed_le (NNReal.continuous_coe.comp
    ((continuous_plaqDev p).comp (hd j hj ⟨x, hx⟩))) continuous_const

end Data

section Cube

variable (C : CubeSystem) (hr : G.IsLogRadius r) {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
  (D : DomainSeq C.toScales e he R) (W : Finset (Site C.size)) {n : ℕ} (hn : n ≤ C.k)

/-- **The data on the plaquettes of the data of a cube are these data**
(`dataPlaqField_averages` for the straight extension `Q^{s*}_n V_n`; Core, `def:cube-minimiser`(ii),
`def:regular-data`). -/
theorem dataPlaqField_cubeData (V : GField G (C.cellNum n)) {j : ℕ} (hj : j ≤ C.k) :
    dataPlaqField hr D (cubeData C hr n hn V) j hj = cubeData C hr n hn V j := by
  rw [cubeData_eq_averages, dataPlaqField_averages, Data.averages_apply_of_le]

/-- **The fields `V_n` with regular data `M^i(Q^{s*}_n V_n)` form a closed set** (Core,
`def:regular-data` with `def:cube-minimiser`(ii), `sec:free-data`), for every constant `ε₁`, every
set `W` and every sequence of domains of the order `n` (`Ω_{n+1} = ∅`): the data of the orders
`j ≤ n` are straight extensions of `V_n`, continuous in it everywhere (`continuous_cubeData_of_le`),
and there are no others.  No smallness of `V_n` is needed. -/
theorem isClosed_setOf_isRegularData_cubeData (hΩ : D.Ω (n + 1) = ∅) (ε₁ : ℝ) :
    IsClosed {V : GField G (C.cellNum n) | IsRegularData hr D W (cubeData C hr n hn V) ε₁} := by
  refine isClosed_setOf_isRegularData hr D W (fun j hj ⟨x, hx⟩ ↦ ?_) ε₁
  have hjn : j ≤ n := not_lt.1 fun h ↦ Finset.notMem_empty x (hΩ ▸ D.Ω_anti h hx)
  simp only [dataPlaqField_cubeData C hr D hn _ hj]
  exact continuous_cubeData_of_le C hr hn hjn

end Cube

end WilsonLoop

end CoreLean
