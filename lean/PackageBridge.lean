import PackageBridgeValid

/-!
Bundled entry points agree with the corresponding source lookups on all
inputs. When the source package has been verified, the extra guarantee for
typed inputs uses the same public name at the source subpath and bundle
root. Both observations satisfy the package client interface.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Package.Bridge

open PackageRename (Table Calls RespectOriginal)

/-- This claim holds without a verification result or a typing assumption. -/
structure Agreement (source bundle : Image) (names : Table) (a b : API)
    (f g : Function) : Prop where
  left : lookup source.graph.program a.target = some f
  right : lookup bundle.graph.program b.target = some g
  spec : SameSpec f g
  body : PackageRename.Functions names f g
  completion : ∀ args out,
    (∃ tr, Exec source.graph.program (start f args) out tr) ↔
    (∃ tr, Exec bundle.graph.program (start g args) out tr)
  execution : ∀ args out calls,
    Exec bundle.graph.program (start g args) out calls ↔
      ∃ tr, Exec source.graph.program (start f args) out tr ∧ Calls names tr calls
  budget : ∀ args fuel, run bundle.graph.program fuel (start g args) =
    PackageRename.attempt names (run source.graph.program fuel (start f args))

/-- In particular, a thrown RangeError is the same completion at both
sites. The history is allowed to differ only by the checked translation. -/
structure Observation (source bundle : Image) (subpath : String) (names : Table)
    (name : String) (f g : Function) (args : Args) (out : Completion) (tr tr' : History) :
    Prop where
  sourcePost : expected f args = some out
  bundlePost : expected g args = some out
  sourceAnswer : Answers source ⟨subpath, name, args⟩ out tr
  bundleAnswer : Answers bundle ⟨".", name, args⟩ out tr'
  calls : Calls names tr tr'
  respect : RespectOriginal names source.graph.program bundle.graph.program (start g args)
  quiet : ∀ (W : Type) (host : Host W) (w : W),
    Reach bundle.graph.program host (start g args) w (.resume out [] tr') w []

variable {source bundle : Image} {subpath file output raw : String} {names : Table}
  {a b : API} {f g : Function}

theorem Bound.execution (bind : Bound source subpath file output names bundle)
    (matched : Match source bundle subpath file names a b) :
    ∃ f g, Agreement source bundle names a b f g := by
  obtain ⟨f,g,left,right,body⟩ := (PackageRename.checked bind.checked).links matched.row
  exact ⟨f, g, left, right, transferred bind.specs matched.row left right, body,
    PackageRename.completion_iff bind.checked matched.row left right,
    PackageRename.execution_iff bind.checked matched.row left right,
    PackageRename.run_eq bind.checked matched.row left right⟩

theorem Agreement.implementations (eq : Agreement source bundle names a b f g)
    (matched : Match source bundle subpath file names a b) (args : Args) :
    implementation source ⟨subpath, a.name, args⟩ = some f ∧
    implementation bundle ⟨".", a.name, args⟩ = some g := by
  constructor
  · change (dispatch source subpath a.name).bind _ = _
    rw [matched.fromSource]
    exact eq.left
  · change (dispatch bundle "." a.name).bind _ = _
    rw [matched.publicName, matched.fromBundle]
    exact eq.right

theorem Agreement.ready (eq : Agreement source bundle names a b f g)
    (matched : Match source bundle subpath file names a b) (args : Args) :
    Ready source ⟨subpath, a.name, args⟩ ↔ Ready bundle ⟨".", a.name, args⟩ := by
  obtain ⟨left,right⟩ := eq.implementations matched args
  constructor
  · rintro ⟨_, found, typed⟩
    cases Option.some.inj (left.symm.trans found)
    exact ⟨g,right,(eq.spec.typed args).mp typed⟩
  · rintro ⟨_, found, typed⟩
    cases Option.some.inj (right.symm.trans found)
    exact ⟨f,left,(eq.spec.typed args).mpr typed⟩

theorem Bound.verified (bind : Bound source subpath file output names bundle)
    (src : Package.Bound raw source) (ok : Package.Verified raw)
    (matched : Match source bundle subpath file names a b) :
    ∃ f g, Agreement source bundle names a b f g ∧
      ∀ args, Typed f args → ∃ out tr tr',
        Observation source bundle subpath names a.name f g args out tr tr' := by
  obtain ⟨f,g,eq⟩ := bind.execution matched
  refine ⟨f,g,eq,?_⟩
  intro args typed
  obtain ⟨_, hit, _, law⟩ := publicAPI src ok a matched.original
  cases Option.some.inj (eq.left.symm.trans hit)
  obtain ⟨admitted,respect,_⟩ := law args typed
  have proof := functions src ok f (List.mem_of_find?_eq_some eq.left)
  obtain ⟨original,out,tr,tr',post,sourceRun,bundleRun,calls,quiet⟩ :=
    PackageRename.verified bind.checked matched.row eq.left eq.right proof admitted
  have bundlePost := (eq.spec.expected args).symm.trans post
  obtain ⟨left,right⟩ := eq.implementations matched args
  exact ⟨out, tr, tr', post, bundlePost,
    ⟨f, left, admitted, respect, post, sourceRun⟩,
    ⟨g, right, (eq.spec.admits args).mp admitted, bind.respected original, bundlePost, bundleRun⟩,
    calls, original, quiet⟩

end JsProof.Package.Bridge
