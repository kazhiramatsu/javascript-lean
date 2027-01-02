import PackagePruneClient
import PackageBridge

/-!
A bundle can omit declarations if the left column of its checked renaming
is closed and contains all the public targets of the selected route.
The comparison runs on the restricted program. Its external statements
refer to the original source graph, including for internal preconditions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.PackagePrune
open Package
open PackageRename (Table RespectOriginal)

def compare (source : Image) (subpath file output : String) (names : Table) : Result Image :=
  let keep := names.map Prod.fst
  if check source subpath keep = true then
    Bridge.compare (view source subpath keep) subpath file output names
  else reject "invalid-pruning" "expected a closed selection covering every public entry on the requested route"

structure Bound (source : Image) (subpath file output : String) (names : Table)
    (bundle : Image) : Prop where
  prune : check source subpath (names.map Prod.fst) = true
  compare : Bridge.Bound (view source subpath (names.map Prod.fst)) subpath file output names bundle

variable {source bundle : Image} {subpath file output raw x y : String} {names : Table}
  {a b : API} {f g : Function}

theorem bound (ok : compare source subpath file output names = .ok bundle) :
    Bound source subpath file output names bundle := by
  unfold compare at ok
  dsimp only at ok
  split at ok
  · exact ⟨by assumption,Bridge.bound ok⟩
  · contradiction

theorem bound_iff :
    compare source subpath file output names = .ok bundle ↔
    Bound source subpath file output names bundle := by
  refine ⟨bound,fun h => ?_⟩
  unfold compare
  dsimp only
  rw [ite_eq_left h.prune]
  exact h.compare.comparison

theorem match_iff {keep : List String} :
    Bridge.Match (view source subpath keep) bundle subpath file names a b ↔
    Bridge.Match source bundle subpath file names a b := by
  constructor
  · intro m
    exact ⟨(view_mem.mp m.original).1,m.bundled,m.path,m.root,m.basename,m.publicName,m.row,
      view_dispatch.symm.trans m.fromSource,m.fromBundle⟩
  · intro m
    exact ⟨view_mem.mpr ⟨m.original,m.path⟩,m.bundled,m.path,m.root,m.basename,m.publicName,m.row,
      view_dispatch.trans m.fromSource,m.fromBundle⟩

theorem Bound.toSource (bind : Bound source subpath file output names bundle)
    (right : b ∈ bundle.api) :
    ∃ a, Bridge.Match source bundle subpath file names a b := by
  obtain ⟨a,m⟩ := bind.compare.toSource right
  exact ⟨a,match_iff.mp m⟩

theorem Bound.toBundle (bind : Bound source subpath file output names bundle)
    (left : a ∈ source.api) (path : a.subpath = subpath) :
    ∃ b, Bridge.Match source bundle subpath file names a b := by
  obtain ⟨b,m⟩ := bind.compare.toBundle (view_mem.mpr ⟨left,path⟩) path
  exact ⟨b,match_iff.mp m⟩

theorem Bound.nonempty (bind : Bound source subpath file output names bundle) :
    ∃ a b, Bridge.Match source bundle subpath file names a b := by
  obtain ⟨a,b,m⟩ := bind.compare.nonempty
  exact ⟨a,b,match_iff.mp m⟩

theorem Bound.execution (bind : Bound source subpath file output names bundle)
    (matched : Bridge.Match source bundle subpath file names a b) :
    ∃ f g, Bridge.Agreement source bundle names a b f g := by
  have ok := checked bind.prune
  obtain ⟨f,g,eq⟩ := bind.compare.execution (match_iff.mpr matched)
  refine ⟨f,g,(ok.lookup_iff.mp eq.left).2,eq.right,eq.spec,eq.body,?_,?_,?_⟩
  · exact fun args out => (ok.completion_iff eq.left).symm.trans (eq.completion args out)
  · intro args out calls
    rw [eq.execution]
    constructor
    · rintro ⟨tr,ran,log⟩
      exact ⟨tr,(ok.execution_iff eq.left).mp ran,log⟩
    · rintro ⟨tr,ran,log⟩
      exact ⟨tr,(ok.execution_iff eq.left).mpr ran,log⟩
  · intro args fuel
    rw [eq.budget,ok.run_eq eq.left]

/-- Every row has a source declaration, even if the bundle entry is private. -/
theorem Bound.left (bind : Bound source subpath file output names bundle)
    (row : names.lookup x = some y) :
    ∃ f, lookup source.graph.program x = some f ∧
      lookup (view source subpath (names.map Prod.fst)).graph.program x = some f := by
  obtain ⟨f,_,left,_,_⟩ := (PackageRename.checked bind.compare.checked).links row
  exact ⟨f,((checked bind.prune).lookup_iff.mp left).2,left⟩

theorem Bound.transfer (bind : Bound source subpath file output names bundle)
    (row : names.lookup x = some y) (left : lookup source.graph.program x = some f)
    (right : lookup bundle.graph.program y = some g) (h : Valid source.graph.program f) :
    Valid bundle.graph.program g := by
  obtain ⟨_,hit,kept⟩ := bind.left row
  cases Option.some.inj (left.symm.trans hit)
  exact bind.compare.transfer row kept right (((checked bind.prune).valid_iff kept).mpr h)

theorem Bound.valid (bind : Bound source subpath file output names bundle)
    (src : Package.Bound raw source) (ok : Package.Verified raw)
    (right : lookup bundle.graph.program y = some g) : Valid bundle.graph.program g := by
  obtain ⟨_,_,row,left,_⟩ := (PackageRename.checked bind.compare.checked).right right
  exact bind.compare.transfer row left right ((checked bind.prune).valid src ok left)

theorem Bound.original (bind : Bound source subpath file output names bundle) {entry : State}
    (h : RespectOriginal names (view source subpath (names.map Prod.fst)).graph.program
      bundle.graph.program entry) :
    RespectOriginal names source.graph.program bundle.graph.program entry := by
  intro t path call used
  obtain ⟨name,row,allow⟩ := h t path call used
  obtain ⟨_,_,kept⟩ := bind.left row
  exact ⟨name,row,(allowed_iff ((checked bind.prune).lookup_iff.mp kept).1).mp allow⟩

theorem Bound.verified (bind : Bound source subpath file output names bundle)
    (src : Package.Bound raw source) (ok : Package.Verified raw)
    (matched : Bridge.Match source bundle subpath file names a b) :
    ∃ f g, Bridge.Agreement source bundle names a b f g ∧
      ∀ args, Typed f args → ∃ out tr tr',
        Bridge.Observation source bundle subpath names a.name f g args out tr tr' := by
  obtain ⟨f,g,eq⟩ := bind.execution matched
  refine ⟨f,g,eq,?_⟩
  intro args typed
  obtain ⟨_,hit,_,law⟩ := publicAPI src ok a matched.original
  cases Option.some.inj (eq.left.symm.trans hit)
  obtain ⟨admitted,respect,_⟩ := law args typed
  have prune := checked bind.prune
  have kept := prune.lookup_iff.mpr ⟨prune.retains matched.fromSource,eq.left⟩
  obtain ⟨original,out,tr,tr',post,ran,bundleRun,calls,quiet⟩ :=
    PackageRename.verified bind.compare.checked matched.row kept eq.right
      (prune.valid src ok kept) admitted
  have bundlePost := (eq.spec.expected args).symm.trans post
  obtain ⟨left,right⟩ := eq.implementations matched args
  exact ⟨out,tr,tr',post,bundlePost,
    ⟨f,left,admitted,respect,post,(prune.execution_iff kept).mp ran⟩,
    ⟨g,right,(eq.spec.admits args).mp admitted,bind.compare.respected original,bundlePost,bundleRun⟩,
    calls,bind.original original,quiet⟩

end JsProof.PackagePrune
