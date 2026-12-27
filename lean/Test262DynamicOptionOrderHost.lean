import Test262DynamicOptionOrderEval

/-!
A native then with a null fulfillment callback and a zero-statement rejection callback. Cover both immediate refusal and refusal after reaction registration. The former briefly invokes the tracking hook and removes the entry in the same turn. The host observes no outstanding rejection at the checkpoint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Order
open Values

-- The monitored host rejects the bare specifier. It supplies an opaque
-- error object, which is never inspected by the empty rejection arm.
abbrev Pool := Async.State Unit

def refuse (s : Pool) (key : Text) (reason : Async.Value) : Option Pool := do
  guard (key = ascii "1")
  s.settle 0 (.rejected reason)

def install (s : Pool) : Option Pool := s.alloc.subscribe 0 ()

def notify (s : Pool) (key : Text) (reason : Async.Value) (early : Bool) : Option Pool :=
  if early then refuse s key reason >>= install
  else install s >>= fun t => refuse t key reason

def drain (s : Pool) : Option (Async.Value × Pool) := do
  let [((),.rejected v)] := s.queue | none
  let t := {s with queue := []}
  return (v,← t.settle 1 (.fulfilled (.scalar .undef)))

structure Handled (reason : Async.Value) (before after : Pool) : Prop where
  selected : before.queue = [((),.rejected reason)]
  waiting : before.lookup 1 = some (.pending [])
  tracked : before.unhandled = []
  callback : drain before = some (reason,after)
  rejected : after.lookup 0 = some (.settled (.rejected reason))
  recovered : after.lookup 1 = some (.settled (.fulfilled (.scalar .undef)))
  quiet : after.queue = [] ∧ after.unhandled = []

theorem tracked_then_removed (reason : Async.Value) :
    ∃ s t, refuse ({} : Pool).alloc (ascii "1") reason = some s ∧ s.unhandled = [0] ∧
      install s = some t ∧ t.unhandled = [] :=
  ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem installed_first (reason : Async.Value) :
    ∃ s t, install ({} : Pool).alloc = some s ∧ s.unhandled = [] ∧
      refuse s (ascii "1") reason = some t ∧ t.unhandled = [] :=
  ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem handled (x y : Text) (reason : Async.Value) (early : Bool) :
    ∃ s t, notify (after x y).tasks (ascii "1") reason early = some s ∧
      Handled reason s t := by
  cases early <;> exact ⟨_,_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem issued_and_handled (x y : Text) (reason : Async.Value) (early : Bool) :
    ∃ key context s t, (operands x y >>= request) = some (key,context) ∧
      key = ascii "1" ∧ Log context.log x y ∧
      notify context.tasks key reason early = some s ∧ Handled reason s t := by
  obtain ⟨s,t,reaction,recovered⟩ := handled x y reason early
  exact ⟨_,_,s,t,issued x y,rfl,final_log x y,reaction,recovered⟩

end JsProof.Test262.DynamicOption.Order
