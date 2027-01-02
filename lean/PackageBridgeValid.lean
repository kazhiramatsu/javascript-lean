import PackageBridgeCompare

/-!
Transport the source obligations on internal calls to the bundle itself.
The checks of domain, precondition and postcondition are needed here. A
body-only renaming cannot justify any claims about foreign specifications.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Package.Bridge

open PackageRename (Table RespectOriginal)

variable {source bundle : Image} {subpath file output raw : String} {names : Table}
  {x y : String} {f g : Function}

theorem SameSpec.total (same : SameSpec f g) (h : Total f) : Total g := by
  obtain ⟨⟨args, admitted⟩, pre, post⟩ := h
  refine ⟨⟨args, (same.admits args).mp admitted⟩, ?_, ?_⟩
  · intro vs typed
    unfold condition
    rw [← same.pre]
    exact pre vs ((same.typed vs).mpr typed)
  · intro vs input
    rw [← same.expected]
    exact post vs ((same.admits vs).mpr input)

theorem Bound.allowed (bind : Bound source subpath file output names bundle)
    (row : names.lookup x = some y) {vs : Args} (ok : Allowed source.graph.program ⟨x,vs⟩) :
    Allowed bundle.graph.program ⟨y,vs⟩ := by
  obtain ⟨f,g,left,right,_⟩ := (PackageRename.checked bind.checked).links row
  have spec := transferred bind.specs row left right
  simp only [Allowed, left, right] at ok ⊢
  exact (spec.admits vs).mp ok

theorem Bound.respected (bind : Bound source subpath file output names bundle) {entry : State}
    (h : RespectOriginal names source.graph.program bundle.graph.program entry) :
    CallsRespect bundle.graph.program entry := by
  intro t steps c used
  obtain ⟨name, row, ok⟩ := h t steps c used
  exact bind.allowed row ok

/-- All lookups, including private helpers, preserve the source function's
totality and its obligations for every admissible input. -/
theorem Bound.transfer (bind : Bound source subpath file output names bundle)
    (row : names.lookup x = some y) (left : lookup source.graph.program x = some f)
    (right : lookup bundle.graph.program y = some g) (h : Valid source.graph.program f) :
    Valid bundle.graph.program g := by
  have spec := transferred bind.specs row left right
  refine ⟨spec.total h.1, ?_⟩
  intro vs input
  obtain ⟨calls, out, _, tr, post, _, ran, _, quiet⟩ :=
    PackageRename.verified bind.checked row left right h ((spec.admits vs).mpr input)
  rw [← spec.expected]
  exact ⟨bind.respected calls, out, tr, post, ran, quiet⟩

theorem Bound.valid (bind : Bound source subpath file output names bundle)
    (src : Package.Bound raw source) (ok : Verified raw)
    (right : lookup bundle.graph.program y = some g) : Valid bundle.graph.program g := by
  obtain ⟨x, f, row, left, _⟩ := (PackageRename.checked bind.checked).right right
  exact bind.transfer row left right (functions src ok f (List.mem_of_find?_eq_some left))

end JsProof.Package.Bridge
