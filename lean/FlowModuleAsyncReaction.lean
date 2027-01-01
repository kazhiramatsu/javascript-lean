import FlowModuleAsyncSlot
import Test262ModuleAsyncQueue

/-! Resolve callback operands from the world at dispatch, preserving
rejection reasons, the array length returned by a push, and the log at
the instant of an assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

open Values (Datum)

def invoke (id : Nat) : ModuleAsync.Method → Command
  | .fulfill i => .read fun s => fetch (ModuleAsync.readInput s i) fun v =>
    .read fun t => match ModuleAsync.entity t v with
      | some (.callable _) => .blocked "recursive thenable"
      | _ => settle id (.fulfilled v)
  | .reject i | .raise i =>
    .read fun s => fetch (ModuleAsync.readInput s i) fun v => settle id (.rejected v)

theorem invoke_eq (id : Nat) (m : ModuleAsync.Method) (s : World) :
    store (invoke id m) s = ModuleAsync.invokeThen s id m := by
  cases m with
  | reject i | raise i =>
    rw [invoke,store_read,store_fetch,ModuleAsync.invokeThen]
    cases ModuleAsync.readInput s i with
    | none => rfl
    | some v => exact settle_eq _ _ _
  | fulfill i =>
    rw [invoke,store_read,store_fetch,ModuleAsync.invokeThen]
    cases ModuleAsync.readInput s i with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [store_read]
      cases ModuleAsync.entity s v with
      | none => exact settle_eq ..
      | some e => cases e <;> first | exact settle_eq .. | rfl

def multiply (id factor : Nat) : Outcome → Command
  | .rejected r => settle id (.rejected r)
  | .fulfilled v => fetch (ModuleAsync.natural v) fun x =>
    fetch (ModuleAsync.exactNumber (x * factor)) fun result => settle id (.fulfilled result)

theorem multiply_eq (id factor : Nat) (r : Outcome) (s : World) :
    store (multiply id factor r) s = ModuleAsync.multiply s id factor r := by
  cases r with
  | rejected => exact settle_eq ..
  | fulfilled v =>
    rw [multiply,store_fetch,ModuleAsync.multiply]
    cases ModuleAsync.natural v with
    | none => rfl
    | some x =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [store_fetch]
      cases ModuleAsync.exactNumber (x * factor) with
      | none => rfl
      | some n => exact settle_eq _ _ _

def push (id : Nat) (d : Datum) : Outcome → Command
  | .rejected r => settle id (.rejected r)
  | .fulfilled _ => .read fun s =>
    let (n,t) := ModuleAsync.pushResult s d
    .write t (settle id (.fulfilled n))

theorem push_eq (id : Nat) (d : Datum) (r : Outcome) (s : World) :
    store (push id d r) s = ModuleAsync.pushJob s id d r := by
  cases r with
  | rejected => exact settle_eq ..
  | fulfilled =>
    rw [push,store_read,store_write,settle_eq]
    rfl

def compare (id : Nat) (expected : List Datum) : Outcome → Command
  | .rejected r => settle id (.rejected r)
  | .fulfilled _ => .read fun s =>
    .write {s with compared := s.log :: s.compared} (.read fun snap =>
      if snap.log = expected then
        .write (ModuleAsync.checked snap true) (settle id normal)
      else
        .write (ModuleAsync.checked snap false) (.read fun u =>
          let (e,t) := ModuleAsync.fresh u .error
          .write t (settle id (.rejected e))))

theorem compare_eq (id : Nat) (expected : List Datum) (r : Outcome) (s : World) :
    store (compare id expected r) s = ModuleAsync.compareJob s id expected r := by
  cases r with
  | rejected => exact settle_eq ..
  | fulfilled =>
    rw [compare,store_read,store_write,store_read,ModuleAsync.compareJob]
    dsimp only
    by_cases h : s.log = expected
    · rw [ite_eq_left h,ite_eq_left h,store_write,settle_eq]
    · rw [ite_eq_right h,ite_eq_right h,store_write,store_read,store_write,settle_eq]

def notify (id : Nat) : Outcome → Command
  | .fulfilled v | .rejected v =>
    .read fun s => .write (ModuleAsync.report s v.truth) (settle id normal)

theorem notify_eq (id : Nat) (r : Outcome) (s : World) :
    store (notify id r) s = ModuleAsync.notifyJob s id r := by
  cases r <;> rw [notify,store_read,store_write,settle_eq] <;> rfl

end JsProof.Test262.ModuleAsyncComposition
