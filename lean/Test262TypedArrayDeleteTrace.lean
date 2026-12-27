import Test262TypedArrayDeleteRemove
import Test262TypedArrayDeleteSetup

/-! The same sequence can mix reflected ordinary writes, accessor
definitions, integer-indexed deletes, and ordinary deletes. Each
expected result is checked against the selected Script mode. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDelete
open Objects
open TypedArrayIndex (Snapshot Sample Prepared)
open TypedArrayOrdinary (Store Step legal permits available)
open Values (Text)

def execute (s : Sample) (strict : Bool) (arg : Text) (h : Store) :
    Instruction → Option Store
  | .change change =>
    let a := change.action arg
    if permits arg a then TypedArrayOrdinary.step arg h a else none
  | .delete ref expected => do
    let key := ref.get arg
    if available key then
      let (removed,t) ← removeAt s.descriptor h key
      if completion strict removed = expected then some t else none
    else none

def run (s : Sample) (strict : Bool) (arg : Text) (h : Store) :
    List Instruction → Option Store
  | [] => some h
  | op :: rest => do
    let t ← execute s strict arg h op
    run s strict arg t rest

inductive One (a : Snapshot) (strict : Bool) (arg : Text) (h : Store) :
    Instruction → Store → Prop where
  | change : legal arg (modification.action arg) →
      Step arg h (modification.action arg) t → One a strict arg h (.change modification) t
  | delete : available (ref.get arg) = true → Removal a h (ref.get arg) yes t →
      One a strict arg h (.delete ref (completion strict yes)) t

inductive History (a : Snapshot) (strict : Bool) (arg : Text) :
    Store → List Instruction → Store → Prop where
  | nil : History a strict arg h [] h
  | cons : One a strict arg h command t → History a strict arg t rest u →
      History a strict arg h (command :: rest) u

variable {s : Sample} {k : TypedArrays.Element} {f : TypedArrayFamily.Factory} {little : Bool}
  {mem : DataViews.Bytes} {strict : Bool} {arg : Text} {h t : Store}

theorem permitted_iff (action : TypedArrayOrdinary.Action) :
    permits arg action = true ↔ legal arg action := by
  cases action with
  | detach => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | property => exact TypedArrayOrdinary.allowed_iff

theorem one_iff (ready : Prepared s k f little mem) :
    execute s strict arg h cmd = some t ↔ One (s.snapshot k f little mem) strict arg h cmd t := by
  constructor
  · intro ok
    cases cmd with
    | change c =>
      rw [execute] at ok
      dsimp only at ok
      cases allow : permits arg (c.action arg) with
      | false => rw [allow] at ok;cases ok
      | true =>
        rw [allow] at ok
        exact .change ((permitted_iff _).mp allow) (TypedArrayOrdinary.step_iff.mp ok)
    | delete ref expected =>
      rw [execute] at ok
      dsimp only at ok
      cases allow : available (ref.get arg) with
      | false => rw [allow] at ok;cases ok
      | true =>
        rw [allow] at ok
        obtain ⟨⟨yes,u⟩,done,matchResult⟩ := Assign.bind_some_iff.mp ok
        change (if completion strict yes = expected then some u else none) = some t at matchResult
        by_cases same : completion strict yes = expected
        · rw [ite_eq_left same] at matchResult
          cases matchResult
          subst expected
          exact .delete allow ((prepared_iff ready).mp done)
        rw [ite_eq_right same] at matchResult;cases matchResult
  · intro ok
    cases ok with
    | change allow acted =>
      rw [execute]
      dsimp only
      rw [ite_eq_left ((permitted_iff _).mpr allow)]
      exact TypedArrayOrdinary.step_iff.mpr acted
    | delete allow done =>
      rw [execute]
      dsimp only
      rw [ite_eq_left allow,(prepared_iff ready).mpr done]
      change (if _ then _ else _) = _
      rw [ite_eq_left rfl]

theorem history_iff (ready : Prepared s k f little mem) :
    run s strict arg h commands = some t ↔
      History (s.snapshot k f little mem) strict arg h commands t := by
  constructor
  · intro ok
    induction commands generalizing h with
    | nil => cases ok;exact .nil
    | cons cmd rest ih =>
      obtain ⟨_,acted,later⟩ := Assign.bind_some_iff.mp ok
      exact .cons ((one_iff ready).mp acted) (ih later)
  · intro trace
    induction trace with
    | nil => rfl
    | cons one _ ih => rw [run,(one_iff ready).mpr one];exact ih

theorem History.unique (ready : Prepared s k f little mem)
    (one : History (s.snapshot k f little mem) strict arg h commands t)
    (two : History (s.snapshot k f little mem) strict arg h commands u) : t = u :=
  Option.some.inj (((history_iff ready).mpr one).symm.trans ((history_iff ready).mpr two))

end JsProof.Test262.TypedArrayDelete
