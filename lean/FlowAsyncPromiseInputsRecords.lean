import FlowAsyncPromiseInputsStart

/-!
Promise.allSettled records are looked up by original index, with
independent reads for the status, expected element and replayed value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInputsComposition
open AsyncPromiseInputs
open AsyncPromiseOrder (State Listener Entry)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseOrder (Rows)

def rows (w : World) (xs : Rows) (i : Nat) : List Spec → Small Bool
  | [] => .done true
  | (b,x)::rest => .read fun _ => fetch (PromiseMethod.lookup i xs) fun actual =>
    .read fun _ => fetch (fixed w x) fun v =>
      if (record actual).matches b v then rows w xs (i+1) rest else .done false

def readOnly (b : Option Bool) (w : World) := b.map fun a => (a,w)

theorem rows_eq (w : World) (xs : Rows) (i : Nat) (items : List Spec) (t : World) :
    effect (rows w xs i items) t = readOnly (records w xs i items) t := by
  induction items generalizing i with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨b,x⟩ := item
    rw [rows,effect,records]
    cases PromiseMethod.lookup i xs with
    | none => rfl
    | some r =>
      rw [fetch,effect]
      cases fixed w x with
      | none => rfl
      | some v =>
        dsimp only [Option.bind_eq_bind,Option.bind,fetch]
        cases (record r).matches b v with
        | true => exact ih (i+1)
        | false => rfl

def helper (o : Origin) (s : State) (r : Outcome) (items : List Spec) : Small Bool :=
  .read fun _ => fetch (outputArray o r) fun g =>
    insist (s.world.helpers && g.op == .allSettled) <|
      if g.count == items.length then rows s.world (s.rows g) 0 items else .done false

theorem helper_eq (o : Origin) (s : State) (r : Outcome) (items : List Spec) (t : World) :
    effect (helper o s r items) t = readOnly (inspect o s r (.settled items)) t := by
  rw [helper,effect,inspect]
  cases outputArray o r with
  | none => rfl
  | some g =>
    change effect (insist _ _) _ =
      readOnly (guard (s.world.helpers && g.op == .allSettled) >>= _) _
    cases s.world.helpers && g.op == .allSettled with
    | false => rfl
    | true =>
      dsimp only [insist,ite_true,Option.bind_eq_bind,Option.bind]
      cases g.count == items.length with
      | false => rfl
      | true => exact rows_eq ..

def probe (o : Origin) (s : State) (r : Outcome) (p : Probe) : Small Bool :=
  match p with
  | .settled items => helper o s r items
  | _ => .read fun _ => fetch (inspect o s r p) .done

theorem probe_eq (o : Origin) (s : State) (r : Outcome) (p : Probe) (w : World) :
    effect (probe o s r p) w = readOnly (inspect o s r p) w := by
  have base (x : Option Bool) :
      effect (.read fun _ => fetch x .done) w = readOnly x w := by cases x <;> rfl
  cases p with
  | settled => exact helper_eq ..
  | _ => exact base _

theorem ordered {o : Origin} {s : State} {r : Outcome} {items : List Spec} {w : World} :
    Flow.Runs machine (probe o s r (.settled items)) w true w ↔
      ∃ g, outputArray o r = some g ∧ s.world.helpers = true ∧
        g.op = .allSettled ∧ g.count = items.length ∧ Ordered s.world (s.rows g) 0 items := by
  rw [Flow.Linear.runs_iff,probe_eq,← helper_iff]
  cases inspect o s r (.settled items) with
  | none => constructor <;> intro h <;> cases h
  | some b => constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.AsyncPromiseInputsComposition
