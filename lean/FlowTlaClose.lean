import FlowTlaNext

/-! The async wrapper closes through an awaited fresh done record.
Successful close returns the saved body result, including a throw. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

def doneRecord (r : Outcome) : Outcome → Action
  | .rejected _ => .blocked "unexpected rejection on iterator close"
  | .fulfilled v => .read fun w => match w.atRef v with
    | some (.iteratorResult _ true) => .done r
    | _ => .blocked "invalid close record"

def close (old : Outcome) : Iteration → Action
  | .keys | .values => .done old
  | .asynchronous => .read fun w =>
    let (obj,t) := w.ref (.iteratorResult ModuleAwait.undef true)
    .write t <| (integrated.lift id (issue (.fulfilled obj))).bind fun token =>
      (clock.lift id (wait .close (.promise token))).bind (doneRecord old)

theorem done_eq (w : World) (old r : Outcome) :
    effect (doneRecord old r) w =
      (do let .fulfilled result := r | none
          let .iteratorResult _ true ← w.atRef result | none
          return (old,w)) := by
  cases r with
  | rejected => rfl
  | fulfilled val =>
    rw [doneRecord,effect]
    dsimp only
    cases w.atRef val with
    | none => rfl
    | some entry =>
      cases entry with
      | iteratorResult _ done => cases done <;> rfl
      | _ => rfl

theorem close_eq (w : World) (old : Outcome) (it : Iteration) :
    effect (close old it) w = ModuleAwait.close w old it := by
  cases it with
  | keys | values => rfl
  | asynchronous =>
    rw [close,effect,ModuleAwait.close]
    generalize w.ref (.iteratorResult ModuleAwait.undef true) = pair
    obtain ⟨obj,t⟩ := pair
    dsimp only
    rw [effect,sequence,Flow.Linear.lift_eq,issue_eq]
    dsimp only [integrated,Flow.Linear.projection,id]
    cases ModuleAwait.issued t.clock.engine (.fulfilled obj) with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
      rw [sequence,Flow.Linear.lift_eq,wait_eq]
      dsimp only [clock,Flow.Linear.projection,id]
      cases ModuleAwait.wait {t.clock with engine := p.2} .close (.promise p.1) with
      | none => rfl
      | some p =>
        dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
        rw [done_eq]
        obtain ⟨val,_⟩ := p; cases val <;> rfl

theorem close_preserves {w t : World} {old r : Outcome} {it : Iteration}
    (h : Flow.Runs machine (close old it) w r t) : r = old := by
  rw [Flow.Linear.runs_iff,close_eq] at h
  cases it with
  | keys | values => cases h; rfl
  | asynchronous =>
    rw [ModuleAwait.close] at h
    obtain ⟨_,_,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨⟨out,_⟩,_,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases out with
    | rejected => contradiction
    | fulfilled =>
      obtain ⟨entry,_,h⟩ := Objects.Assign.bind_some_iff.mp h
      cases entry with
      | iteratorResult _ flag => cases flag <;> cases h; rfl
      | _ => contradiction

end JsProof.Test262.TlaComposition
