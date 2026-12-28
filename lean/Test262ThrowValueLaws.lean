import Test262ThrowValueControl

/-!
Handler arguments and post-stores are exposed in the generic laws. A normal finalizer retains the incoming completion with the finalizer's effects. An abrupt finalizer replaces it. Neither path can turn a failed body evaluation into a successful proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFlow
variable {S V : Type} {u x v : V} {body : Action S V} {k : Handler S V}
  {s t w : S} {f : Action S V} {e : Result V} {out : Outcome S V}

def raise (x : V) : Action S V := fun s => some (.thrown x,s)
def value (x : V) : Action S V := fun s => some (.normal (some x),s)
def empty : Action S V := fun s => some (.normal none,s)

theorem caught_iff (hit : body s = some (.thrown x,t)) :
    Execution u body (some k) none s out ↔
    ∃ r, k x t = some r ∧ restore u r = out := by
  rw [← run_iff,run,hit]
  change (k x t >>= fun r => some (restore u r)) = some out ↔ _
  constructor
  · intro h
    obtain ⟨r,h,eq⟩ := GeneratorMeta.unpack h
    exact ⟨r,h,Option.some.inj eq⟩
  · rintro ⟨_,h,rfl⟩
    exact GeneratorMeta.repack h rfl

theorem caught (hit : body s = some (.thrown x,t)) (handled : k x t = some (e,w)) :
    Execution u body (some k) none s (e.fill u,w) :=
  (caught_iff hit).mpr ⟨_,handled,rfl⟩

theorem bypass (hit : body s = some (e,t)) (ok : e.fault = none) :
    Execution u body (some k) none s (e.fill u,t) :=
  ⟨_,_,hit,.bypass ok,.absent⟩

theorem thrown_undefined (s : S) (u : V) (k : Handler S V) :
    run u (raise u) (some k) none s = (k u s >>= fun r => some (restore u r)) := rfl

theorem normal_keeps {handler : Option (Handler S V)} {r prior : Outcome S V}
    (hit : body s = some r) (first : Handled handler r prior)
    (finish : f prior.2 = some (.normal slot,w)) :
    Execution u body handler (some f) s (prior.1.fill u,w) :=
  ⟨_,_,hit,first,.normal finish rfl⟩

theorem abrupt_replaces {handler : Option (Handler S V)} {r prior : Outcome S V}
    (hit : body s = some r) (first : Handled handler r prior)
    (finish : f prior.2 = some (e,w)) (abrupt : e.normalExit = false) :
    Execution u body handler (some f) s (e.fill u,w) :=
  ⟨_,_,hit,first,.abrupt finish abrupt⟩

theorem rethrow (s : S) (u x : V) :
    Execution u (raise x) (some raise) none s (.thrown x,s) :=
  caught (t := s) (x := x) (e := .thrown x) rfl rfl

theorem once (s : S) (u x : V) :
    Execution u (raise x) (some value) none s (.normal (some x),s) :=
  caught (t := s) (x := x) (e := .normal (some x)) rfl rfl

theorem after_return (u x v : V) (s : S) (k : Handler S V) :
    Execution u (fun s => some (.returned x,s)) (some k) (some (raise v)) s (.thrown v,s) :=
  abrupt_replaces (r := (.returned x,s)) (e := .thrown v) rfl (.bypass rfl) rfl rfl

theorem after_throw (s : S) (u x v : V) :
    Execution u (raise x) none (some (value v)) s (.thrown x,s) :=
  normal_keeps (r := (.thrown x,s)) (slot := some v) rfl .absent rfl

theorem unsupported {k f} (bad : body s = none) :
    ¬Execution u body k f s out := by
  rintro ⟨_,_,yes,_⟩
  rw [bad] at yes
  cases yes

end JsProof.Test262.TryFlow
