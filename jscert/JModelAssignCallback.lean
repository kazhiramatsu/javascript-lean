import JModelAssignDelivery
import Test262Assign

/-! Dispatch the closed accessor bodies, preserving updates before a
throw. An unsupported binding poisons the realm instead of permitting
the enclosing script to handle it as an expected TypeError. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AssignVM
open Objects (Heap ObjectId Key Descriptor)
open Test262.Assignments (Locals Realm V)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence fetch insist)
open Flow.Linear.Commands (receipt exact_run)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
abbrev Code := Flow.Linear.Code Realm
variable {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.Assignments (Callback store callbacks)
open Flow.OrdinaryAccess (Dispatcher Dispatches)

def resolve (id : ObjectId) : List (ObjectId × Callback) → Option Callback
  | [] => none
  | (k,v) :: tail => if id = k then some v else resolve id tail

def reject : Code TransferVM.Completion :=
  .read fun h => .write {h with extra := {h.extra with invalid := true}} (.done .typeError)

def raise : Code TransferVM.Completion :=
  .read fun h =>
    let (id,t) := h.allocate {}
    .write t <| .read fun u =>
      .write {u with extra := {u.extra with errors := id::u.extra.errors}}
        (.done (.throwValue (.object id)))

def perform : Option Callback → List V → Code TransferVM.Completion
  | some .empty,[] => .done (.normal .undef)
  | some .raise,_ => raise
  | some (.save name throws),[x] => .read fun h =>
      if (h.load name).isSome then
        .write (store h name x) (if throws then raise else .done (.normal .undef))
      else reject
  | some (.append text),[] => .read fun h =>
      match h.extra.log with
      | none => reject
      | some prior =>
        .write {h with extra := {h.extra with log := some (prior ++ [text])}} (.done (.normal .undef))
  | _,_ => reject

def fire : Dispatcher Locals Empty Empty :=
  fun id _ args => .read fun h => perform (resolve id h.extra.functions) args

def failure (h : Realm) : Objects.Outcome Locals V :=
  (.typeError,{h with extra := {h.extra with invalid := true}})

def error (h : Realm) : Objects.Outcome Locals V :=
  let (id,t) := h.allocate {}
  (.throwValue (.object id),{t with extra := {t.extra with errors := id::t.extra.errors}})

def answer (found : Option Callback) (args : List V) (h : Realm) : Objects.Outcome Locals V :=
  match found,args with
  | some .empty, [] => (.normal .undef,h)
  | some .raise, _ => error h
  | some (.save name throws), [x] =>
    if (h.load name).isSome then
      let saved := store h name x
      if throws then error saved else (.normal .undef,saved)
    else failure h
  | some (.append text), [] =>
    match h.extra.log with
    | none => failure h
    | some prior => (.normal .undef,{h with extra := {h.extra with log := some (prior ++ [text])}})
  | _, _ => failure h

theorem performed (found args h) : effect (perform found args) h = some (answer found args h) := by
  cases found with
  | none => cases args <;> rfl
  | some cb =>
    cases cb with
    | empty => cases args <;> rfl
    | raise => rfl
    | append text =>
      cases args with
      | nil => rw [perform,effect,answer]; cases h.extra.log <;> rfl
      | cons => rfl
    | save name throws =>
      rcases args with _|⟨x,_|_⟩
      · rfl
      · rw [perform,effect,answer]
        cases (h.load name).isSome <;> cases throws <;> rfl
      · rfl

theorem resolved (id : ObjectId)
    (lookup : List (ObjectId × Callback) → Option Callback)
    (empty : lookup [] = none)
    (cons : ∀ k v tail, lookup ((k,v) :: tail) = if id = k then some v else lookup tail)
    (xs : List (ObjectId × Callback)) : resolve id xs = lookup xs := by
  induction xs with
  | nil => exact empty.symm
  | cons pair tail ih => rw [cons,resolve,ih]

theorem invoked (id self args h) : callbacks id self args h =
    answer (resolve id h.extra.functions) args h := by
  symm
  unfold answer callbacks
  congr 1
  apply resolved <;> intros <;> rfl

theorem fire_effect (id self args h) : effect (fire id self args) h = some (callbacks id self args h) := by
  rw [fire,effect,performed,invoked]

theorem dispatches : Dispatches machine fire callbacks := by
  intro id self args h out t
  rw [runs_iff,fire_effect]

end JsProof.JSCert.Registered.AssignVM
