import Test262AsyncHead
import Test262AsyncEdgeComplete

/-!
The array adapter allocates one pair of fresh promises per pull.
The function promise and the two user .then capabilities live at
stable addresses 0, 3 and 4 throughout all pulls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncHead
open AsyncEdge (issue value)
open Async (State Outcome)

abbrev Tasks := State Tag

def itemResult (v : Option Nat) := Outcome.fulfilled (value v)

theorem item_supported (v : Option Nat) : (itemResult v).supported = true := by
  cases v <;> rfl

def wrapper (s : Tasks) (v : Option Nat) : Tasks :=
  s.alloc.alloc.notify (s.fresh+1) [] (itemResult v)

def subscribed (s : Tasks) (v : Option Nat) : Tasks :=
  let t := wrapper s v
  {t with queue := t.queue ++ [(.unwrap s.fresh v,itemResult v)],
          unhandled := t.unhandled.erase (s.fresh+1)}

def arm (s : Tasks) (v : Option Nat) : Tasks :=
  (subscribed s v).put s.fresh (.pending [.resume s.fresh v])

theorem ready_wrapper (s : Tasks) (v : Option Nat) :
    (wrapper s v).lookup (s.fresh+1) = some (.settled (itemResult v)) :=
  s.alloc.alloc.put_here _ _

theorem ready_adapter (s : Tasks) (v : Option Nat) :
    (subscribed s v).lookup s.fresh = some (.pending []) := by
  change (wrapper s v).lookup s.fresh = _
  rw [wrapper,State.notify_preserves _ _ _ _ _ (Nat.succ_ne_self _)]
  rw [State.alloc_preserves _ _ (Nat.lt_succ_self s.fresh)]
  exact s.allocated

theorem pull_armed (s : Tasks) (v : Option Nat) :
    issue s (pull s.fresh v) = some (arm s v) := by
  have settle : s.alloc.alloc.settle (s.fresh+1) (itemResult v) = some (wrapper s v) :=
    State.settle_pending s.alloc.allocated _ (item_supported v)
  have enqueue : (wrapper s v).subscribe (s.fresh+1) (.unwrap s.fresh v) =
      some (subscribed s v) := State.subscribe_settled (ready_wrapper s v) _
  have awaitResult : (subscribed s v).subscribe s.fresh (.resume s.fresh v) =
      some (arm s v) := State.subscribe_pending (ready_adapter s v) _
  change (s.alloc.alloc.settle (s.fresh+1) (itemResult v) >>= fun t =>
    issue t [.on (s.fresh+1) (.unwrap s.fresh v),.on s.fresh (.resume s.fresh v)]) = _
  rw [settle]
  change ((wrapper s v).subscribe (s.fresh+1) (.unwrap s.fresh v) >>= fun t =>
    issue t [.on s.fresh (.resume s.fresh v)]) = _
  rw [enqueue]
  change ((subscribed s v).subscribe s.fresh (.resume s.fresh v) >>= fun t =>
    issue t []) = _
  rw [awaitResult]
  rfl

theorem existing {s : Tasks} {id : Nat} (lt : id < s.fresh) (v : Option Nat) :
    (arm s v).lookup id = s.lookup id := by
  rw [arm,State.put_other _ _ _ _ (Nat.ne_of_gt lt)]
  change (wrapper s v).lookup id = _
  have lt' := Nat.lt_succ_of_lt lt
  rw [wrapper,State.notify_preserves _ _ _ _ _ (Nat.ne_of_gt lt')]
  rw [State.alloc_preserves _ _ lt',State.alloc_preserves _ _ lt]

structure Watching (s : Tasks) : Prop where
  fresh : 4 < s.fresh
  outer : s.lookup 0 = some (.pending [.inspect])
  check : s.lookup 3 = some (.pending [.notify])
  host : s.lookup 4 = some (.pending [])
  handled : s.unhandled = []

structure Armed (s : Tasks) (id : Nat) (v : Option Nat) : Prop extends Watching s where
  zero : id ≠ 0
  three : id ≠ 3
  four : id ≠ 4
  adapter : s.lookup id = some (.pending [.resume id v])
  queue : s.queue = [(.unwrap id v,itemResult v)]

theorem arm_fresh {s : Tasks} (watch : Watching s) (empty : s.queue = []) (v : Option Nat) :
    Armed (arm s v) s.fresh v := by
  have lt4 := watch.fresh
  have lt3 := Nat.lt_trans (by decide : 3 < 4) lt4
  have lt0 := Nat.lt_trans (by decide : 0 < 4) lt4
  have handled : (arm s v).unhandled = [] := by
    change (if (itemResult v).isRejection && ([] : List Tag).isEmpty then
      (s.fresh+1) :: s.unhandled else s.unhandled).erase (s.fresh+1) = []
    rw [watch.handled]
    rfl
  have kept : Watching (arm s v) :=
    ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt4),
      (existing lt0 v).trans watch.outer,(existing lt3 v).trans watch.check,
      (existing lt4 v).trans watch.host,handled⟩
  refine ⟨kept,Nat.ne_of_gt lt0,Nat.ne_of_gt lt3,Nat.ne_of_gt lt4,
    (subscribed s v).put_here _ _,?_⟩
  change s.queue ++ [] ++ [(.unwrap s.fresh v,itemResult v)] = _
  rw [empty]
  rfl

def clear (s : Tasks) : Tasks := {s with queue := []}

theorem Watching.clear {s : Tasks} (h : Watching s) : Watching (AsyncHead.clear s) :=
  ⟨h.fresh,h.outer,h.check,h.host,h.handled⟩

theorem Armed.resuming {s : Tasks} {id v} (h : Armed s id v) :
    Watching ((clear s).notify id [.resume id v] (ready id)) := by
  refine ⟨h.fresh,?_,?_,?_,h.handled⟩
  · exact ((clear s).notify_preserves _ _ _ _ h.zero).trans h.outer
  · exact ((clear s).notify_preserves _ _ _ _ h.three).trans h.check
  · exact ((clear s).notify_preserves _ _ _ _ h.four).trans h.host

end JsProof.Test262.AsyncHead
