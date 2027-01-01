import FlowAsyncThenableRegister

/-! Settle each row at most once. Aggregate settlement and reaction
result settlement are separate attempts using distinct capabilities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)

def propose : Option Outcome → Command
  | none => .done ()
  | some r => attempt AsyncThenable.aggregateCap r

theorem propose_eq (v : Option Outcome) (s : Frame) :
    store (propose v) s = s.propose v := by
  cases v with
  | none => rfl
  | some r => exact attempt_eq _ r _

theorem winner {s : Frame}
    (first : s.world.claimed.contains AsyncThenable.aggregateCap.token = true) (v : Option Outcome) :
    Ran (propose v) s s :=
  ran_iff.mpr ((propose_eq ..).trans (AsyncThenable.already_won first v))

def receive (f : File) (i : Nat) (child : Pair) (r : Outcome) : Command :=
  .read fun s =>
    insist (i < f.inputs.length && (PromiseMethod.lookup i s.rows).isNone)
      (.write (s.receive i r) (.read fun t =>
        (propose (AsyncThenable.target f.operation f.inputs.length t.rows r)).bind
          fun _ => attempt child Async.unitResult))

theorem receive_eq (f : File) (i : Nat) (child : Pair) (r : Outcome) (s : Frame) :
    store (receive f i child r) s = AsyncThenable.element f s i child r := by
  rw [receive,store_read,store_test,store_write,store_read,store_then,propose_eq,
    AsyncThenable.element]
  dsimp only
  cases (i < f.inputs.length && (PromiseMethod.lookup i s.rows).isNone) with
  | false => rfl
  | true =>
    dsimp only [guard,Option.bind_eq_bind,Option.bind]
    cases (s.receive i r).propose (AsyncThenable.target f.operation f.inputs.length
        (s.receive i r).rows r) with
    | none => rfl
    | some t => exact attempt_eq _ _ t

theorem received {f : File} {i : Nat} {child : Pair} {r : Outcome} {s t : Frame}
    (h : Ran (receive f i child r) s t) :
    i < f.inputs.length ∧ PromiseMethod.lookup i s.rows = none ∧ t.rows = (i,r)::s.rows := by
  rw [ran_iff,receive_eq] at h
  exact AsyncThenable.element_at h

end JsProof.Test262.AsyncThenableComposition
