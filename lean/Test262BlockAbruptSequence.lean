import Test262ThrowValueLaws

/-!
ECMA-262 edition 16 StatementList evaluation. Carry an earlier value only over an empty result slot. An abrupt completion preempts the entire continuation, including any reads and mutations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockAbrupt
open TryFlow (Action Outcome)
open GeneratorMeta (unpack repack)

variable {S V : Type}

def fill (old : Option V) (r : TryFlow.Result V) :=
  match old with
  | none => r
  | some v => r.fill v

def follow (a b : Action S V) : Action S V := fun s => do
  let (r,t) ← a s
  match r with
  | .normal prior => do
    let (q,u) ← b t
    pure (fill prior q,u)
  | other => pure (other,t)

inductive Followed (a b : Action S V) (s : S) : Outcome S V → Prop where
  | stop : a s = some (r,t) → r.normalExit = false → Followed a b s (r,t)
  | more : a s = some (.normal prior,t) → b t = some (q,u) → Followed a b s (fill prior q,u)

variable {a b : Action S V} {s t : S} {out : Outcome S V}

theorem follow_iff : follow a b s = some out ↔ Followed a b s out := by
  constructor
  · intro eq
    obtain ⟨⟨r,u⟩,h,eq⟩ := unpack eq
    cases r with
    | normal slot =>
      obtain ⟨⟨q,v⟩,more,eq⟩ := unpack eq
      cases eq
      exact .more h more
    | _ => cases eq;exact .stop h rfl
  · intro h
    cases h with
    | stop hit abrupt =>
      rename_i result _
      cases result with
      | normal => cases abrupt
      | _ => exact repack hit rfl
    | more hit rest => exact repack hit (repack rest rfl)

theorem unchanged {r} (first : a s = some (r,t)) (ended : r.normalExit = false)
    (b : Action S V) : follow a b s = some (r,t) :=
  follow_iff.mpr (.stop first ended)

theorem threw {v} (first : a s = some (.thrown v,t)) (b : Action S V) :
    follow a b s = some (.thrown v,t) :=
  unchanged first rfl b

theorem returned {v} (first : a s = some (.returned v,t)) (b : Action S V) :
    follow a b s = some (.returned v,t) :=
  unchanged first rfl b

theorem empty_fills {v u} (first : a s = some (.normal (some v),t))
    (more : b t = some (.normal none,u)) :
    follow a b s = some (.normal (some v),u) :=
  follow_iff.mpr (.more first more)

theorem present_wins {v prior u} (first : a s = some (.normal prior,t))
    (more : b t = some (.normal (some v),u)) :
    follow a b s = some (.normal (some v),u) := by
  cases prior <;> exact follow_iff.mpr (.more first more)

end JsProof.Test262.BlockAbrupt
