import Test262PromiseExecutorConstructor

/-!
Only a valid capability permits GetPromiseResolve, iterator acquisition, resolution, rejection or reaction installation. A poison getter reached after successful construction becomes the argument of the custom reject function. A poison method is harmless on an empty input. The custom capability's two functions have empty bodies, so neither call can throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseExecutor
inductive Payload where
  | direct (actual : Actual)
  | emptyArray
  | aggregate
  | typeError
  | testError
  deriving Repr

inductive Event where
  | getResolve
  | iterator
  | finished
  | invoke (reject : Bool) (x : Payload)
  | register
  deriving Repr

def emptyActions : AsyncPromiseIter.Op → List Event
  | .all | .allSettled => [.iterator,.finished,.invoke false .emptyArray]
  | .any => [.iterator,.finished,.invoke true .aggregate]
  | .race => [.iterator,.finished]

def follow : Method → Actual → Option (List Event)
  | .group _ .missing,_ => some [.getResolve,.invoke true .typeError]
  | .group _ .throwsOnGet,_ => some [.getResolve,.invoke true .testError]
  | .group op .ordinary,.array none
  | .group op .throwsOnCall,.array none => some (.getResolve :: emptyActions op)
  | .direct reject,v => some [.invoke reject (.direct v)]
  | .dependent,.omitted => some [.register]
  | _,_ => none

def route (x : Trial) (r : Completion) : Option (List Event) :=
  match r.error with
  | some _ => some []
  | none => follow x.method x.argument

theorem no_lookup {x : Trial} {r : Completion} {e : Failure} (failed : r.error = some e) :
    route x r = some [] := by rw [route,failed]

theorem valid_callbacks {xs : Body} {r : Completion} (exec : Evaluate {} xs r)
    (ok : r.error = none) : r.state.cells = ⟨.callback,.callback⟩ := by
  have full := full_effect exec (by intro f eq; rw [ok] at eq; cases eq)
  apply r.state.cells.supplied.mp
  exact r.state.cells.well_formed.mp (full.2.1.symm.trans ok)

theorem guarded_getter (op : AsyncPromiseIter.Op) (v : Actual) :
    follow (.group op .throwsOnGet) v = some [.getResolve,.invoke true .testError] := rfl

theorem guarded_method (op : AsyncPromiseIter.Op) :
    follow (.group op .throwsOnCall) (.array none) =
    follow (.group op .ordinary) (.array none) := rfl

theorem follow_nonempty {op : Method} {v : Actual} (h : follow op v = some []) : False := by
  cases op with
  | direct => cases h
  | dependent => cases v <;> cases h
  | group k d =>
    cases d with
    | missing | throwsOnGet => cases h
    | ordinary | throwsOnCall =>
      cases v with
      | array value => cases value <;> cases h
      | _ => cases h

theorem no_effects_iff (x : Trial) (r : Completion) :
    route x r = some [] ↔ r.error.isSome = true := by
  rw [route]
  cases r.error with
  | none =>
    constructor
    · intro h; exact False.elim (follow_nonempty h)
    · intro h; cases h
  | some f => exact ⟨fun _ => rfl,fun _ => rfl⟩

def Method.subscribes : Method → Bool
  | .dependent => true
  | _ => false

theorem only_dependency {x : Trial} {r : Completion} {events : List Event}
    (run : route x r = some events) :
    events = [.register] ↔ x.method.subscribes = true ∧ r.error = none := by
  rw [route] at run
  cases err : r.error with
  | some f =>
    rw [err] at run
    cases run
    exact ⟨(fun h => by cases h),(fun h => by cases h.2)⟩
  | none =>
    rw [err] at run
    cases op : x.method with
    | dependent =>
      rw [op] at run
      cases v : x.argument <;> rw [v] at run <;> cases run
      exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
    | direct reject =>
      rw [op] at run
      cases run
      exact ⟨(fun h => by cases h),(fun h => by cases h.1)⟩
    | group which d =>
      rw [op] at run
      have start : ∃ tail, events = .getResolve :: tail := by
        cases d with
        | missing | throwsOnGet => cases run; exact ⟨_,rfl⟩
        | ordinary | throwsOnCall =>
          cases arg : x.argument with
          | array v =>
            rw [arg] at run
            cases v <;> cases run
            exact ⟨_,rfl⟩
          | _ => rw [arg] at run; cases run
      obtain ⟨tail,rfl⟩ := start
      exact ⟨(fun h => by cases h),(fun h => by cases h.1)⟩

end JsProof.Test262.PromiseExecutor
