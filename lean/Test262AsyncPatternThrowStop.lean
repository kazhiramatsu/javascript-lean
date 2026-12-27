import Test262AsyncPatternThrowPrepare

/-!
The expression and declaration setup must succeed. Only an abrupt
completion of BindingInitialization can justify the synchronous assertion.
The success branch starts a suspended async generator and cannot pass.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Action entryState bindValue log abrupt_bind normal_bind unknown_bind)

def callBody (p : Program) (v : Val) : Action Unit := do
  bindValue p.pattern v
  log .suspended

def capture (expected : Runtime.Error) : Destructuring.Step Unit → Option Store
  | some (.error actual,s) => if actual = expected then some s else none
  | _ => none

theorem capture_iff {a : Destructuring.Step Unit} {err : Runtime.Error} {s : Store} :
    capture err a = some s ↔ a = some (.error err,s) := by
  cases a with
  | none => constructor <;> intro h <;> cases h
  | some pair =>
    rcases pair with ⟨out,s'⟩
    cases out with
    | ok => constructor <;> intro h <;> cases h
    | error actual =>
      rw [capture]
      split
      · rename_i eq
        cases eq
        constructor <;> intro h <;> cases h <;> rfl
      · rename_i ne
        constructor
        · intro bad; cases bad
        · intro bad; cases bad; exact False.elim (ne rfl)

theorem call_abrupt {p : Program} {v : Val} {s t : Store} {err : Runtime.Error} :
    (callBody p v).run s = some (.error err,t) ↔
    (bindValue p.pattern v).run s = some (.error err,t) := by
  rw [callBody]
  constructor
  · intro result
    cases h : (bindValue p.pattern v).run s with
    | none => rw [unknown_bind h] at result; cases result
    | some pair =>
      rcases pair with ⟨out,s'⟩
      cases out with
      | ok => rw [normal_bind h] at result; cases result
      | error => rw [abrupt_bind h] at result; exact result
  · exact fun h => abrupt_bind h _

theorem suspended {p : Program} {v : Val} {s t : Store}
    (h : (bindValue p.pattern v).run s = some (.ok (),t)) :
    (callBody p v).run s = some (.ok (),t.push .suspended) := by
  rw [callBody,normal_bind h]
  rfl

def interrupted (p : Program) : Option Store :=
  match (prepare p).run (entryState p.call) with
  | some (.ok v,s) => capture p.expected ((callBody p v).run s)
  | _ => none

def Stopped (p : Program) (t : Store) : Prop :=
  ∃ v s, Prepared p v s ∧ (bindValue p.pattern v).run s = some (.error p.expected,t)

theorem interrupted_iff {p : Program} {t : Store} :
    interrupted p = some t ↔ Stopped p t := by
  rw [interrupted]
  constructor
  · intro seen
    cases pre : (prepare p).run (entryState p.call) with
    | none => rw [pre] at seen; cases seen
    | some pair =>
      rcases pair with ⟨answer,s⟩
      cases answer with
      | ok v => rw [pre] at seen; exact ⟨v,s,prepare_iff.mp pre,call_abrupt.mp (capture_iff.mp seen)⟩
      | error => rw [pre] at seen; cases seen
  · rintro ⟨v,s,pre,failed⟩
    rw [prepare_iff.mpr pre]
    exact capture_iff.mpr (call_abrupt.mpr failed)

theorem Stopped.exact {p : Program} {v : Val} {s t : Store}
    (stopped : Stopped p t) (ready : Prepared p v s) :
    (callBody p v).run s = some (.error p.expected,t) := by
  obtain ⟨_,_,other,action⟩ := stopped
  obtain ⟨rfl,rfl⟩ := ready.unique other
  exact call_abrupt.mpr action

theorem Stopped.no_generator {p : Program} {v : Val} {s t : Store}
    (stopped : Stopped p t) (ready : Prepared p v s) (u : Store) :
    (callBody p v).run s ≠ some (.ok (),u) := by
  rw [stopped.exact ready]
  intro bad
  cases bad

theorem prep_failure {p : Program} {e : Runtime.Error} {t : Store}
    (bad : (prepare p).run (entryState p.call) = some (.error e,t)) :
    interrupted p = none := by rw [interrupted,bad]

theorem unknown_not_failure {p : Program} {v : Val} {s : Store}
    (pre : Prepared p v s) (bad : (bindValue p.pattern v).run s = none) :
    interrupted p = none := by
  rw [interrupted,prepare_iff.mpr pre]
  change capture _ ((callBody p v).run s) = _
  rw [callBody,unknown_bind bad]
  rfl

end JsProof.Test262.AsyncPatternThrow
