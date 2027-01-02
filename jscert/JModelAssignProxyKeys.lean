import JModelAssignMethods
import JModelAssignSeries
import Test262AssignProxy

/-! Independent materialization of the key list. Symbol terms advance
the fresh counter in input order, including repeated descriptions.
A count update precedes the construction of the actual return list. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCopy
open Objects (Heap Object ObjectId Descriptor Key Outcome)
open Objects.Assign (program Event)
open Objects.Proxies (Report)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Test262.ProxyAssignments (Realm Binding hooks methods OwnTrap KeysTrap KeyTerm KeyResult)
variable {i : ObjectId} {h u t : Realm} {k : Key} {b : Binding} {A : Type}

abbrev Code := Flow.Linear.Code Realm
abbrev Result (A : Type) := Code (Objects.Completion A)
abbrev Store := Test262.ProxyAssignments.State
open Test262.ProxyAssignments (materialize returned increment)

def invalid : Result A :=
  .read fun h => .write {h with extra := {h.extra with invalid := true}} (.done .typeError)

def raise : Result A :=
  .read fun h =>
    let (id,t) := h.allocate {}
    .write t <| .read fun u =>
      .write {u with extra := {u.extra with errors := id::u.extra.errors}}
        (.done (.throwValue (.object id)))

def term : KeyTerm → Code Key
  | .text s => .done (.string s)
  | .symbol => .read fun h =>
    .write {h with extra := {h.extra with fresh := h.extra.fresh + 1}} (.done (.symbol h.extra.fresh))

def list (xs : List KeyTerm) : Code (List Key) := Flow.Events.compile term xs

theorem materialized (xs h) : effect (list xs) h = some (materialize h xs) := by
  unfold list
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.Events.compile,sequence]
    cases x <;> dsimp only [term,effect,Option.bind_eq_bind,Option.bind_some] <;>
      rw [sequence,ih] <;> rfl

def ret : KeyResult → Result (List Key)
  | .stored => .read fun h =>
    match h.extra.keys with
    | none => invalid
    | some ks => .done (.normal ks)
  | .listed xs => (list xs).bind fun ks => .done (.normal ks)

theorem ret_effect (x h) : effect (ret x) h = some (returned h x) := by
  cases x with
  | stored =>
    rw [ret,effect,returned]
    cases h.extra.keys <;> rfl
  | listed xs =>
    rw [ret,sequence,materialized,returned]
    cases materialize h xs <;> rfl

def keys : KeysTrap → Result (List Key)
  | .raise => raise
  | .result false x => ret x
  | .result true x => .read fun h =>
    match h.extra.count with
    | some n =>
      if n < 2^53 then .write {h with extra := {h.extra with count := some (n+1)}} (ret x)
      else invalid
    | none => invalid

theorem keys_effect (x h) : effect (keys x) h = some (KeysTrap.run h x) := by
  cases x with
  | raise => rfl
  | result count result =>
    cases count with
    | false => exact ret_effect _ _
    | true =>
      rw [keys,effect,KeysTrap.run,increment]
      cases h.extra.count with
      | none => rfl
      | some n =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,guard]
        by_cases small : n < 2^53
        · rw [ite_eq_left small,ite_eq_left small,effect,ret_effect]
          rfl
        · rw [ite_eq_right small,ite_eq_right small]; rfl

end JsProof.JSCert.Registered.ProxyCopy
