import FlowClassProxyOriginInvoke

/-! Event instructions observe the realm after the invocation. A read
    of the captured descriptor is its own instruction. Rejected assertions
    cannot contribute events to a successful trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyOrigin.OriginFlow
open Objects
open GeneratorMeta (V key)
open Flow.Linear (effect machine sequence fetch insist lookup test)
open Flow.Linear.Commands (receipt)

def caught (expected : ErrorKind) (e : Effect) : Code (List Event) :=
  match e.decision with
  | .raised c =>
    .read fun s =>
    insist (decide (c.kind = expected) && e.origin 0 s.plan.origin.handler == 0)
      (.done [.caught e.method c])
  | _ => .blocked "expected an exception"

def actuals (e : Effect) : Code (List Event) :=
  match e.decision with
  | .arguments => .read fun s =>
    insist (e.origin 0 s.plan.origin.handler == 0) (.done [.array e.method])
  | _ => .blocked "expected the trap arguments"

def instruction : Command → Code (List Event)
  | .change c => (edit c).bind fun _ => .done []
  | .revoke => revoke.bind fun _ => .done []
  | .throws expected op => (perform 0 op).bind (caught expected)
  | .perform op => (perform 0 op).bind fun e =>
    match e.decision with
    | .accepted => .done []
    | _ => .blocked "expected normal completion"
  | .array op => (perform 0 op).bind actuals
  | .descriptor =>
    .read fun s =>
    fetch s.saved fun saved =>
      insist (saved.1 == 0) (.done [.descriptor saved.2])

theorem origin_preserved (e : Effect) (caller s) :
    (e.commit caller s).plan = s.plan := by
  rw [Effect.commit]
  cases e.capture <;> rfl

theorem step_effect (c s) :
    effect (instruction c) s = step s c := by
  cases c with
  | change c =>
    rw [instruction,sequence,edited,step]
    cases s.change c <;> rfl
  | revoke =>
    rw [instruction,sequence,revoked,step]
    cases s.revoke <;> rfl
  | descriptor =>
    rw [instruction,effect,step]
    cases s.saved with
    | none => rfl
    | some saved =>
      rcases saved with ⟨i,d⟩
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases i == 0 <;> rfl
  | perform op =>
    rw [instruction,sequence,performed,step]
    cases invoke s op with
    | none => rfl
    | some e =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,commit]
      cases e.decision <;> rfl
  | throws expected op =>
    rw [instruction,sequence,performed,step]
    cases invoke s op with
    | none => rfl
    | some e =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,commit,caught]
      cases e.decision with
      | raised cause =>
        rw [effect,origin_preserved]
        dsimp only
        cases decide (cause.kind = expected) && e.origin 0 s.plan.origin.handler == 0 <;> rfl
      | _ => rfl
  | array op =>
    rw [instruction,sequence,performed,step]
    cases invoke s op with
    | none => rfl
    | some e =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,commit,actuals]
      cases e.decision with
      | arguments =>
        rw [effect,origin_preserved]
        cases e.origin 0 s.plan.origin.handler == 0 <;> rfl
      | _ => rfl

theorem stepped {c s events t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction c) s)
      (Flow.VM.start (.done events) t) ↔ Step s c (events,t) := by
  rw [Flow.Linear.trace_iff,step_effect,step_iff]

end JsProof.Test262.ProxyOrigin.OriginFlow
