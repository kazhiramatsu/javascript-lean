import JModelAssignMethods
import JModelAssignSeries
import Test262AssignArray

/-! Commit even a failed array shrink. The boolean returned by Set
controls the assignment plan, not whether we keep the updated object. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}

open Objects.Arrays (store writeLength asLength resize writeElement lengthOf)
open Test262.ArrayAssignments (hooks rangeError)

abbrev Code := Flow.Linear.Code Realm

def invalid : Objects.Calls Test262.ArrayAssignments.State := fun _ _ _ s =>
  (.typeError,{s with extra := {s.extra with invalid := true}})

def range : Code (Objects.Completion Bool) := .read fun h =>
  let (id,t) := h.allocate {}
  .write t <| .read fun u =>
    .write {u with extra := {u.extra with errors := id::u.extra.errors}}
      (.done (.throwValue (.object id)))

def storeResult (i : ObjectId) (result : Bool × Object) : Code (Objects.Completion Bool) :=
  .read fun h => .write (h.setNode i result.2) (.done (.normal result.1))

def setLength (i : ObjectId) (o : Object) (n : Nat) (w : Bool) (v : V) :
    Code (Objects.Completion Bool) :=
  if !w then .done (.normal false) else
    match v with
    | .primitive (.number x) =>
      match asLength x with
      | none => range
      | some m => storeResult i (resize o n m)
    | _ => .blocked "non-numeric length"

theorem length_effect (i o n w v h) :
    effect (setLength i o n w v) h = writeLength rangeError h i o n w v := by
  cases w with
  | false => rfl
  | true =>
    cases v with
    | primitive d =>
      cases d with
      | number x =>
        dsimp only [setLength,writeLength,Bool.not_true,Bool.false_eq_true,ite_false]
        cases asLength x <;> rfl
      | _ => rfl
    | _ => rfl

def set (i : ObjectId) (k : Key) (v : V) : Code (Objects.Completion Bool) :=
  .read fun h => fetch (h.node i) fun o =>
    if o.prototype.isSome then .blocked "inherited assignment" else
      fetch (lengthOf o) fun (n,w) =>
        if k = lengthKey then setLength i o n w v else
          match o.own k with
          | some (.accessor ..) => .blocked "accessor destination"
          | _ => storeResult i (writeElement o n w k v)

theorem set_effect (i k v h) :
    effect (set i k v) h = Objects.Arrays.write rangeError h i k v := by
  rw [set,effect,Objects.Arrays.write]
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [fetch]
    cases o.prototype.isSome with
    | true => rfl
    | false =>
      rw [ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true)]
      cases lengthOf o with
      | none => rfl
      | some p =>
        obtain ⟨n,w⟩ := p
        dsimp only [fetch]
        by_cases eq : k = lengthKey
        · rw [ite_eq_left eq,ite_eq_left eq,length_effect]
        rw [ite_eq_right eq,ite_eq_right eq]
        rcases o.own k with _|⟨_|_⟩ <;> rfl

def source : Handler Test262.ArrayAssignments.State :=
  ProxyTransfer.handler hooks (ProxyTransfer.callbacks hooks invalid) Objects.Assign.noBox

def port : Handler Test262.ArrayAssignments.State
  | _,.write i k v => .read fun h =>
      if isArray h i then set i k v else source (.write i k v)
  | _,req => source req

theorem handles : Handles methods port := by
  have ok : Handles (Objects.Proxies.methods hooks invalid) source := ProxyTransfer.handles (ProxyTransfer.implemented hooks invalid) Objects.Assign.noBox
  intro B req h
  cases req with
  | box v => exact ok (.box v) h
  | keys i => exact ok (.keys i) h
  | own i k => exact ok (.own i k) h
  | read i k => exact ok (.read i k) h
  | write i k v =>
    dsimp only [port,effect,Objects.Assign.Request.invoke,methods,Objects.Arrays.methods]
    cases isArray h i with
    | true => exact set_effect i k v h
    | false => exact ok (.write i k v) h

end JsProof.JSCert.Registered.ArrayTransfer
