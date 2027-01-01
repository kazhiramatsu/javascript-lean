import FlowClassTrapInvoke

/-! A saved descriptor or key list is a snapshot. Direct lookups
    and counter reads instead observe the current world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyEffects.EffectsFlow
open Objects
open GeneratorMeta (V key str num flag)
open Values (Text)
open Flow.Linear (effect machine sequence fetch insist isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def saved (x : String) (field : Field) : Code ResultValue :=
  .read fun s => fetch s.saved fun pair =>
  insist (x == pair.1) <|
  fetch (property pair.2 field) fun v => .done (returned v)

theorem saved_effect (x field s) :
    effect (saved x field) s = evaluate s (.member x field) := by
  rw [saved,effect,evaluate,World.lookup]
  cases s.saved with
  | none => rfl
  | some pair =>
    rcases pair with ⟨y,d⟩
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases x == y <;> cases property d field <;> rfl

def expression : Expr → Code ResultValue
  | .invoke op => perform op
  | .tracked => .read fun s => fetch s.track fun v => .done (returned v)
  | .member x field => saved x field
  | .ownTarget k => .read fun s => .done (.normal (.own (s.target.own k)))

theorem evaluated (expr s) : effect (expression expr) s = evaluate s expr := by
  cases expr with
  | invoke op => exact performed op s
  | tracked => rw [expression,effect,evaluate]; cases s.track <;> rfl
  | member x f => exact saved_effect x f s
  | ownTarget => rfl

def instruction : Command → Code (List Event)
  | .update cs => (change cs).bind fun _ => .done []
  | .preventOther => .read fun s => .write {s with otherClosed := true} (.done [])
  | .save x op => .read fun s =>
    match s.saved with
    | some _ => .blocked "already saved"
    | none => (perform op).bind fun
      | .normal v => .read fun t => .write {t with saved := some (x,v)} (.done [])
      | _ => .blocked "failure while obtaining snapshot"
  | .observe expr test => (expression expr).bind fun r =>
    fetch (observe r test) fun event => .done [event]

theorem step_effect (c s) : effect (instruction c) s = step s c := by
  cases c with
  | update cs =>
    rw [instruction,sequence,changed,step]
    cases s.change cs <;> rfl
  | preventOther => rfl
  | save x op =>
    rw [instruction,effect,step]
    cases s.saved with
    | some => rfl
    | none =>
      dsimp only
      rw [sequence,performed]
      cases invoke s op with
      | none => rfl
      | some p => rcases p with ⟨_|_|_,_⟩ <;> rfl
  | observe expr test =>
    rw [instruction,sequence,evaluated,step]
    cases evaluate s expr with
    | none => rfl
    | some p =>
      rcases p with ⟨r,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases observe r test <;> rfl

theorem stepped {s c es t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction c) s)
      (Flow.VM.start (.done es) t) ↔ Step s c (es,t) := by
  rw [Flow.Linear.trace_iff,step_effect,step_iff]

end JsProof.Test262.ProxyEffects.EffectsFlow
