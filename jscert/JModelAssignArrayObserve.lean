import JModelAssignArrayInvoke

/-! Read the array length before traversing the compared entries.
Every expected slot has its own branch, and the whole comparison is
read-only. Hole reads use the realm's explicit undefined policy. -/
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

open Test262.ArrayAssignments (Literal compareFrom same observe)

def checks (ok : Bool) (h : Realm) : Option (Unit × Realm) :=
  if ok then some ((),h) else none

theorem guarded {ok pass : Bool} {x : Code Unit} (got : effect x h = checks pass h) :
    effect (insist ok x) h = checks (ok && pass) h := by
  cases ok with
  | false => rfl
  | true => exact got

def slots (o : Object) : Nat → List Literal → Code Unit
  | _,[] => .done ()
  | n,x::xs => .read fun _ => insist (same o (indexKey n) x) (slots o (n+1) xs)

theorem slots_effect (o n xs h) :
    effect (slots o n xs) h = checks (compareFrom o n xs) h := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [slots,effect,compareFrom]
    exact guarded (ih (n + 1))

def inspect (name : String) (check : Object → Code Unit) : Code Unit :=
  .read fun h => fetch (named h name) fun id =>
    insist (isArray h id) <| .read fun u => fetch (u.node id) check

theorem inspect_effect (name : String) {check : Object → Code Unit} {test : Object → Bool}
    (ok : ∀ o, effect (check o) h = checks (test o) h) :
    effect (inspect name check) h = (observe h name test).map receipt := by
  rw [inspect,effect,observe]
  cases named h name with
  | none => rfl
  | some id =>
    dsimp only [fetch]
    cases isArray h id with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,effect]
      cases h.node id with
      | none => rfl
      | some o =>
        dsimp only [fetch]
        rw [ok]
        cases test o <;> rfl

def compare (name : String) (vs : List Literal) : Code Unit :=
  inspect name (fun o =>
    insist (same o lengthKey (.number false vs.length)) (slots o 0 vs))

theorem compared (name vs h) :
    effect (compare name vs) h =
      (observe h name (fun o => Test262.ArrayAssignments.compare o vs)).map receipt :=
  inspect_effect name (fun o => guarded (slots_effect o 0 vs h))

end JsProof.JSCert.Registered.ArrayTransfer
