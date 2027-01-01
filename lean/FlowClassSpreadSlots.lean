import FlowClassSpreadCollect
import Test262SpreadLaws

/-! Each operand gets a fresh cursor. The result retains all completed
    items and the final cursor on failure as well as on success. The
    caller's scratch state is restored on both paths. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.SpreadScripts.SpreadFlow
open Flow (Runs)
open Flow.Linear (Cell machine expansion effect runs_iff sequence)
open JsProof.Spread (End Access)

abbrev World := State × Cursor
abbrev Command := Flow.Linear.Code World

variable {s t : State} {c : Cursor} {env : Setup}

def expansionOf (seq : Sequence) : Command Run :=
  (Cell.right.nested seq.start (Flow.Iteration.spread seq.ops seq.fuel)).bind fun pair =>
    .done ⟨pair.1.1,pair.2,pair.1.2⟩

theorem expanded (seq : Sequence) (w : World) :
    effect (expansionOf seq) w = seq.run.map (fun out => (out,w)) := by
  rw [expansionOf,sequence,Cell.returned,Flow.Iteration.spread_effect,Sequence.run]
  cases JsProof.Spread.expand seq.ops seq.start seq.fuel <;> rfl

theorem expansion_iff {seq w out u} :
    Runs machine (expansionOf seq) w out u ↔ Iterated seq out ∧ w = u := by
  rw [runs_iff,expanded,← iteration_iff]
  cases seq.run with
  | none => exact ⟨fun bad => (by cases bad),fun h => by cases h.1⟩
  | some r =>
    rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

def update (f : State → State) : Command Unit :=
  .read fun w => .write (f w.1,w.2) (.done ())

def perform : Action → Command Unit
  | .atom n => update (fun current => current.add n)
  | .missing => update State.unbound
  | .iterate seq assign =>
    (expansionOf seq).bind fun out =>
    update (fun current => current.accept assign out)

def finish (c : Cursor) (t : State) : Unit × World := ((),t,c)

theorem perform_effect (a : Action) (s : State) (c : Cursor) :
    effect (perform a) (s,c) = (a.eval s).map (finish c) := by
  cases a with
  | iterate seq assign =>
    rw [perform,sequence,expanded,Action.eval]
    cases seq.run <;> rfl
  | _ => rfl

def slots (env : Setup) : List Slot → Command Unit
  | [] => .done ()
  | x::xs =>
    .read fun w =>
      match w.1.failure with
      | some _ => .done ()
      | none =>
        Flow.Linear.fetch (classify env x) fun a =>
        (perform a).bind fun _ => slots env xs

theorem slots_effect (env : Setup) (s : State) (xs : List Slot) (c : Cursor) :
    effect (slots env xs) (s,c) = (execute env s xs).map (finish c) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [slots,effect,execute]
    cases s.failure with
    | some => rfl
    | none =>
      rw [Flow.Linear.lookup]
      cases classify env x with
      | none => rfl
      | some a =>
        change effect ((perform a).bind (fun _ => slots env xs)) (s,c) =
          (a.eval s >>= fun u => execute env u xs).map (finish c)
        rw [sequence,perform_effect]
        cases a.eval s with
        | none => rfl
        | some mid => exact ih mid

theorem slots_iff {xs} :
    Runs machine (slots env xs) (s,c) () (t,c) ↔ Evaluates env s xs t := by
  rw [runs_iff,slots_effect,← execute_iff]
  cases execute env s xs with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some u =>
    constructor <;> intro h <;> cases h <;> rfl

theorem retained {xs u} (ran : Runs machine (slots env xs) (s,c) () u) : u.2 = c := by
  rw [runs_iff,slots_effect] at ran
  cases hit : execute env s xs <;> rw [hit] at ran <;> cases ran <;> rfl

end JsProof.Test262.SpreadScripts.SpreadFlow
