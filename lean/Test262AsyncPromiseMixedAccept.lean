import Test262AsyncPromiseMixedTimeline

/-!
The certificate independently checks arrival-based group results, all indexed output assertions, actual observer delivery and settled slots. A missing handler forwarding a falsy rejection to $DONE cannot substitute for a fulfilled observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open AsyncPromiseOrder (State Group Listener Entry)
open AsyncPromiseInputs (Ordered records_iff)
open AsyncPromiseIter (guardSome)
open Async (Outcome bind_some)

def confirmed (f : File) (g : Group) (s : State) (r : Outcome) : Bool :=
  (inspect f g s r).any (fun xs => xs.all id)

def Satisfies (f : File) (g : Group) (s : State) (r : Outcome) : Prop :=
  match f.watch with
  | .same x => r = .fulfilled (.scalar x.value)
  | .joined _ expected =>
    g.op = .any ∧ r = .rejected g.value ∧ g.count = f.values.length ∧
      Joined (s.rows g) 0 g.count expected
  | .records specs =>
    s.world.helpers = true ∧ g.op = .allSettled ∧ r = .fulfilled g.value ∧
      g.count = specs.length ∧ Ordered s.world (s.rows g) 0 specs

theorem confirmed_ok {f : File} {g : Group} {s : State} {r : Outcome}
    (ok : confirmed f g s r = true) : Satisfies f g s r := by
  unfold confirmed inspect at ok
  unfold Satisfies
  cases w : f.watch <;> rw [w] at ok
  · rename_i x
    change (decide (r = .fulfilled (.scalar x.value)) && true) = true at ok
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  · rename_i msg text
    cases valid : (g.op == .any && decide (r = .rejected g.value)) with
    | false => rw [valid] at ok; cases ok
    | true =>
      rw [valid] at ok
      obtain ⟨op,arg⟩ := Bool.and_eq_true_iff.mp valid
      change ((errors (s.rows g) 0 g.count >>= _) : Option (List Bool)).any _ = true at ok
      cases joined : errors (s.rows g) 0 g.count with
      | none => rw [joined] at ok; cases ok
      | some actual =>
        rw [joined] at ok
        change (g.count == f.values.length && (decide (actual = text) && true)) = true at ok
        obtain ⟨size,rest⟩ := Bool.and_eq_true_iff.mp ok
        have same : actual = text := of_decide_eq_true (Bool.and_eq_true_iff.mp rest).1
        subst actual
        exact ⟨beq_iff_eq.mp op,of_decide_eq_true arg,Nat.eq_of_beq_eq_true size,
          (errors_iff _ _ _ _).mp joined⟩
  · rename_i specs
    cases valid : (s.world.helpers && g.op == .allSettled && decide (r = .fulfilled g.value)) with
    | false => rw [valid] at ok; cases ok
    | true =>
      rw [valid] at ok
      obtain ⟨first,arg⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨helpers,op⟩ := Bool.and_eq_true_iff.mp first
      dsimp only at ok
      cases len : (g.count == specs.length) with
      | false => rw [len] at ok; cases ok
      | true =>
        rw [len] at ok
        change ((AsyncPromiseInputs.records s.world (s.rows g) 0 specs >>= _) :
          Option (List Bool)).any _ = true at ok
        cases cells : AsyncPromiseInputs.records s.world (s.rows g) 0 specs with
        | none => rw [cells] at ok; cases ok
        | some b =>
          rw [cells] at ok
          cases b
          · cases ok
          · exact ⟨helpers,beq_iff_eq.mp op,of_decide_eq_true arg,Nat.eq_of_beq_eq_true len,
              (records_iff _ _ _ _).mp cells⟩

def resultAt (s : State) (i : Nat) : Option Outcome :=
  match s.world.tasks.lookup i with
  | some (.settled r) => some r
  | _ => none

theorem resultAt_iff {s : State} {i : Nat} {r : Outcome} :
    resultAt s i = some r ↔ s.world.tasks.lookup i = some (.settled r) := by
  unfold resultAt
  cases h : s.world.tasks.lookup i with
  | none => constructor <;> intro h <;> cases h
  | some slot =>
    cases slot with
    | pending => constructor <;> intro h <;> cases h
    | settled => constructor <;> intro h <;> cases h <;> rfl

def observed (f : File) (c : Context) (s : State) : Bool :=
  match resultAt s c.group.cap.dest with
  | none => false
  | some r =>
    decide (AsyncPromiseOrder.expected c.group (s.rows c.group) = some r) &&
    confirmed f c.group s r && (s.rows c.group).length == c.group.count &&
    s.entries.any (fun e => e.listener.cap == c.watcher && e.arg == r) &&
    decide (resultAt s c.watcher.dest = some Async.unitResult)

def File.complete (f : File) (last : Snapshot) : Bool :=
  let s := last.state
  observed f last.context s && s.progress && s.hostOK &&
    s.listeners.all (AsyncPromiseOrder.delivered s) &&
    (List.range s.world.tasks.fresh).all (fun i => (resultAt s i).isSome)

def File.Success (f : File) (last : Snapshot) : Prop :=
  f.Execution last ∧ f.complete last = true

def File.check (f : File) := f.run.any f.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  constructor
  · intro h
    cases run : f.run with
    | none => rw [run] at h; cases h
    | some last =>
      rw [run] at h
      exact ⟨last,(f.run_iff last).mp run,h⟩
  · rintro ⟨last,run,h⟩
    rw [(f.run_iff last).mpr run]
    exact h

end JsProof.Test262.AsyncPromiseMixed
