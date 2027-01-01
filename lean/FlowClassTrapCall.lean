import FlowClassTrapTarget

/-! A handler can change its target, mark a flag, or increment
    the counter. A locally built descriptor, in contrast, is isolated. -/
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

def counted (c : Change) : Code Unit :=
  .read fun s =>
  insist (decide (s.count < 9007199254740991)) <|
  (target.embed (modify c)).bind fun _ =>
  .read fun t => .write {t with count := s.count+1} (.done ())

theorem counted_effect (c s) :
    effect (counted c) s = (s.record c).map receipt := by
  rw [counted,effect,World.record]
  by_cases ok : s.count < 9007199254740991
  · rw [decide_eq_true ok,insist,ite_eq_left rfl,sequence,Flow.Linear.Cell.embedded,modify_effect]
    rw [show (guard (s.count < 9007199254740991) : Option Unit) = some () by
      unfold guard; rw [ite_eq_left ok]; rfl]
    dsimp only [target]
    cases edit s.target c <;> rfl
  · rw [decide_eq_false ok]
    rw [show (guard (s.count < 9007199254740991) : Option Unit) = none by
      unfold guard; rw [ite_eq_right ok]; rfl]
    rfl

def before (op : Operation) : Before → Code Unit
  | .quiet => .done ()
  | .mark => .read fun s => .write {s with marked := true} (.done ())
  | .preventCount => counted .prevent
  | .defineCount d => fetch op.key? fun k => counted (.define k d)

theorem before_effect (op b s) :
    effect (before op b) s = (b.run s op).map receipt := by
  cases b with
  | preventCount => exact counted_effect .prevent s
  | defineCount d =>
    rw [before,Before.run]
    cases op.key? with
    | none => rfl
    | some k => exact counted_effect (.define k d) s
  | _ => rfl

def reply (op : Operation) : Reply → Code Raw
  | .scalar v => .done (.scalar v)
  | .keys vs => .done (.keys vs)
  | .descriptor d => .done (.own (some d.complete))
  | .extensible numeric => .read fun s =>
    .done (.scalar (if numeric then num (if s.target.extensible then 1 else 0)
      else flag s.target.extensible))
  | .currentOwn => .read fun s =>
    fetch op.key? fun k => .done (.own (s.target.own k))
  | .localOwn t cs fixed =>
    (isolate {} (construct t cs)).bind fun localResult =>
    fetch (fixed <|> op.key?) fun k => .done (.own (localResult.2.own k))

theorem reply_effect (op r s) : Reads s (reply op r) (r.evaluate s.target op) := by
  cases r with
  | currentOwn =>
    rw [Reads,reply,effect,Reply.evaluate]
    cases op.key? <;> rfl
  | localOwn t cs fixed =>
    rw [Reads,reply,sequence,Flow.Linear.isolate_eq,constructed,Reply.evaluate]
    cases update t.start cs <;> cases (fixed <|> op.key?) <;> rfl
  | _ => rfl

def trap (op : Operation) : Code Raw :=
  .read fun s =>
  insist (decide (s.plan.trap.method = op.method)) <|
  (before op s.plan.trap.before).bind fun _ => reply op s.plan.trap.reply

theorem trap_effect (op s) :
    effect (trap op) s = call s op := by
  rw [trap,effect,call]
  cases decide (s.plan.trap.method = op.method) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,sequence,before_effect]
    cases s.plan.trap.before.run s op with
    | none => rfl
    | some t =>
      have ok := reply_effect op s.plan.trap.reply t
      unfold Reads at ok
      dsimp only [receipt,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [ok]
      cases s.plan.trap.reply.evaluate t.target op <;> rfl

theorem called {op s v t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (trap op) s)
      (Flow.VM.start (.done v) t) ↔ Called s op (v,t) := by
  rw [Flow.Linear.trace_iff,trap_effect,call_iff]

end JsProof.Test262.ProxyEffects.EffectsFlow
