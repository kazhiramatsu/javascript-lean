import Test262ThrowValueLaws

/-!
An ordinary function with a protected block followed by a return of a literal. The call boundary preserves the final store even when a return or throw replaces an earlier completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFlow
variable {S V : Type}

/-- A call consumes a return. A normal try completion reaches the trailing
    return; a throw propagates to the caller. Other escaping transfers are
    not valid function completions. -/
def discharge (fallback : V) : Result V → Option (Except V V)
  | .normal _ => some (.ok fallback)
  | .returned x => some (.ok x)
  | .thrown x => some (.error x)
  | _ => none

inductive Discharged (fallback : V) : Result V → Except V V → Prop where
  | fallbackValue : Discharged fallback (.normal slot) (.ok fallback)
  | returned : Discharged fallback (.returned x) (.ok x)
  | thrown : Discharged fallback (.thrown x) (.error x)

theorem discharge_iff {fallback : V} {r v} :
    discharge fallback r = some v ↔ Discharged fallback r v := by
  constructor
  · intro h
    cases r with
    | normal x => cases h;exact .fallbackValue
    | returned x => cases h;exact .returned
    | thrown x => cases h;exact .thrown
    | _ => cases h
  · intro h
    cases h <;> rfl

def call (u fallback : V) (body : Action S V) (k : Option (Handler S V))
    (f : Option (Action S V)) (s : S) : Option (Except V V × S) := do
  let out ← run u body k f s
  let answer ← discharge fallback out.1
  pure (answer,out.2)

def Called (u fallback : V) (body : Action S V) (k : Option (Handler S V))
    (f : Option (Action S V)) (s : S) (answer : Except V V) (t : S) :=
  ∃ r, Execution u body k f s (r,t) ∧ Discharged fallback r answer

theorem call_iff {u fallback : V} {body : Action S V} {k f s answer t} :
    call u fallback body k f s = some (answer,t) ↔ Called u fallback body k f s answer t := by
  constructor
  · intro h
    obtain ⟨⟨r,t'⟩,hr,h⟩ := GeneratorMeta.unpack h
    obtain ⟨a,ha,h⟩ := GeneratorMeta.unpack h
    cases h
    exact ⟨r,run_iff.mp hr,discharge_iff.mp ha⟩
  · rintro ⟨r,hr,ha⟩
    exact GeneratorMeta.repack (run_iff.mpr hr) (GeneratorMeta.repack (discharge_iff.mpr ha) rfl)

theorem Called.deterministic {u fallback : V} {body : Action S V} {k f s a b t w}
    (one : Called u fallback body k f s a t)
    (two : Called u fallback body k f s b w) : a = b ∧ t = w :=
  Prod.mk.inj (Option.some.inj ((call_iff.mpr one).symm.trans (call_iff.mpr two)))

theorem cleanup_return {u fallback x : V} {body : Action S V} {k f s prior r t}
    (hit : body s = some r) (first : Handled k r prior)
    (finish : f prior.2 = some (.returned x,t)) :
    Called u fallback body k (some f) s (.ok x) t :=
  ⟨_,abrupt_replaces (e := .returned x) hit first finish rfl,.returned⟩

theorem cleanup_throw {u fallback x : V} {body : Action S V} {k f s prior r t}
    (hit : body s = some r) (first : Handled k r prior)
    (finish : f prior.2 = some (.thrown x,t)) :
    Called u fallback body k (some f) s (.error x) t :=
  ⟨_,abrupt_replaces (e := .thrown x) hit first finish rfl,.thrown⟩

theorem cleanup_normal {u fallback : V} {body : Action S V} {k f s r e w t slot answer}
    (hit : body s = some r) (first : Handled k r (e,w))
    (finish : f w = some (.normal slot,t))
    (prior : Discharged fallback (e.fill u) answer) :
    Called u fallback body k (some f) s answer t :=
  ⟨_,normal_keeps hit first finish,prior⟩

end JsProof.Test262.TryFlow
