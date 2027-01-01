import FlowAsyncThenableCall
import Test262AsyncThenableRegister

/-! Register one reaction per iterable input before attaching the
observer. Split the registration trace at an arbitrary input boundary. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)

def enqueue (index : Nat) (v : Async.Value) : Command :=
  grant.bind fun cap =>
    (attempt cap (.fulfilled v)).bind fun _ => listen cap.dest (.element index)

theorem enqueue_eq (index : Nat) (v : Async.Value) (s : Frame) :
    store (enqueue index v) s = AsyncThenable.enqueue s index v := by
  rw [enqueue,store_continue (grant_eq s),store_then,attempt_eq,AsyncThenable.enqueue]
  dsimp only
  change (s.allocate.attempt s.world.fresh (.fulfilled v) >>= _) = _
  cases s.allocate.attempt s.world.fresh (.fulfilled v) with
  | none => rfl
  | some t => exact listen_eq _ _ t

def register (index : Nat) : List Async.Value → Command
  | [] => .done ()
  | v :: rest => (enqueue index v).bind fun _ => register (index+1) rest

theorem register_eq (index : Nat) (xs : List Async.Value) (s : Frame) :
    store (register index xs) s = AsyncThenable.register s index xs := by
  induction xs generalizing index s with
  | nil => rfl
  | cons v xs ih =>
    rw [register,store_then,enqueue_eq,AsyncThenable.register]
    cases AsyncThenable.enqueue s index v with
    | none => rfl
    | some t => exact ih (index+1) t

theorem registered {index : Nat} {xs : List Async.Value} {s t : Frame} :
    Ran (register index xs) s t ↔ AsyncThenable.Registered s index xs t := by
  rw [ran_iff,register_eq,AsyncThenable.register_iff]

private theorem append_at {index : Nat} {xs ys : List Async.Value} {s t : Frame} :
    AsyncThenable.Registered s index (xs ++ ys) t ↔
      ∃ u, AsyncThenable.Registered s index xs u ∧
        AsyncThenable.Registered u (index + xs.length) ys t := by
  induction xs generalizing index s with
  | nil =>
    constructor
    · intro h; exact ⟨s,.stop,h⟩
    · rintro ⟨_,start,rest⟩; cases start; exact rest
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    constructor
    · intro h
      cases h with
      | next first tail =>
        obtain ⟨u,prefixRun,suffixRun⟩ := ih.mp tail
        exact ⟨u,.next first prefixRun,suffixRun⟩
    · rintro ⟨u,head,tail⟩
      cases head with
      | next first rest => exact .next first (ih.mpr ⟨u,rest,tail⟩)

theorem registered_append {index : Nat} {xs ys : List Async.Value} {s t : Frame} :
    Ran (register index (xs ++ ys)) s t ↔
      ∃ u, Ran (register index xs) s u ∧ Ran (register (index + xs.length) ys) u t := by
  rw [registered,append_at]
  exact exists_congr fun _ => and_congr registered.symm registered.symm

def observe (chained : Bool) : Command :=
  .read fun s => (listen AsyncThenable.aggregateCap.dest .inspect).bind fun _ =>
    if chained then listen s.world.fresh.dest .report else .done ()

theorem observe_eq (chained : Bool) (s : Frame) :
    store (observe chained) s = s.observe chained := by
  rw [observe,store_read,store_then,listen_eq,AsyncThenable.State.observe]
  cases s.listen AsyncThenable.aggregateCap.dest .inspect with
  | none => rfl
  | some t =>
    cases chained with
    | false => rfl
    | true => exact listen_eq _ _ t

def setup (f : File) : Command :=
  match f.sequence with
  | none => .done ()
  | some (_,n) => push n

theorem setup_eq (f : File) : store (setup f) f.initial = f.setup := by
  unfold setup AsyncThenable.File.setup
  cases f.sequence with
  | none => rfl
  | some x => exact push_eq x.2 f.initial

def start (f : File) : Command :=
  insist (!f.inputs.isEmpty) ((setup f).bind fun _ =>
    grant.bind fun _ => (register 0 f.inputs).bind fun _ => observe f.client.chained)

theorem start_eq (f : File) : store (start f) f.initial = f.start := by
  rw [start,store_test,store_then,setup_eq,AsyncThenable.File.start]
  cases (guard (!f.inputs.isEmpty) : Option Unit) with
  | none => rfl
  | some u =>
    cases f.setup with
    | none => rfl
    | some s =>
      change store (grant.bind _) s = _
      rw [store_continue (grant_eq s),store_then,register_eq]
      change (AsyncThenable.register s.allocate 0 f.inputs >>= _) =
        (AsyncThenable.register s.allocate 0 f.inputs >>= fun t => t.observe f.client.chained)
      cases AsyncThenable.register s.allocate 0 f.inputs with
      | none => rfl
      | some t => exact observe_eq _ t

end JsProof.Test262.AsyncThenableComposition
