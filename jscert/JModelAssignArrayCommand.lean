import JModelAssignArraySetup

/-! Compare target and result by identity rather than structural
equality. A missing binding cannot satisfy this check. -/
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

open Test262.ArrayAssignments (Statement same step)
open Flow.Linear.Gate (found)

def command : Statement → Code Unit
  | .declare name x => setup name x
  | .set name k x => setItem name k x
  | .lock k w => restrict k w
  | .whenProxy => .done ()
  | .proxy ps keys =>
    .read fun h => insist h.extra.binding.isNone (proxy ps keys)
  | .identical =>
    .read fun h => fetch (named h "result") fun r =>
      .read fun t => fetch (named t "target") fun i =>
        if r = i then .done () else .blocked "different identities"
  | .same name k x => inspect name (fun o => insist (same o k x) (.done ()))
  | .compare name vs => compare name vs
  | .invoke xs use => invoke xs use

theorem command_effect (s h) : effect (command s) h = (step h s).map receipt := by
  cases s with
  | declare name x => exact setup_effect name x h
  | set name k x => exact set_item name k x h
  | lock k w => exact restrict_effect k w h
  | whenProxy => rfl
  | proxy ps keys =>
    dsimp only [step,Test262.ArrayAssignments.simple,command,effect]
    cases h.extra.binding.isNone with
    | false => rfl
    | true => exact proxy_effect ps keys h
  | identical =>
    dsimp only [step,Test262.ArrayAssignments.simple,command,effect]
    apply found
    intro r
    rw [effect]
    apply found
    intro i
    by_cases eq : r = i
    · rw [ite_eq_left eq,ite_eq_left eq]; rfl
    · rw [ite_eq_right eq,ite_eq_right eq]; rfl
  | same name k x =>
    dsimp only [step,Test262.ArrayAssignments.simple,command]
    apply inspect_effect
    intro o
    cases same o k x <;> rfl
  | compare name vs => exact compared name vs h
  | invoke xs use => exact invoke_effect xs use h

theorem identical :
    Runs machine (command .identical) h () t ↔
      t = h ∧ ∃ i, named h "result" = some i ∧ named h "target" = some i := by
  rw [runs_iff,command,effect]
  cases named h "result" with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,_,bad,_⟩; cases bad
  | some x =>
    dsimp only [fetch,effect]
    cases named h "target" with
    | none =>
      constructor
      · intro bad; cases bad
      · rintro ⟨_,_,_,bad⟩; cases bad
    | some y =>
      dsimp only [fetch]
      constructor
      · intro ok
        by_cases eq : x = y
        · rw [ite_eq_left eq] at ok
          cases ok
          exact ⟨rfl,_,congrArg some eq,rfl⟩
        · rw [ite_eq_right eq] at ok; cases ok
      · rintro ⟨rfl,i,eq,eq'⟩
        cases eq; cases eq'
        rw [ite_eq_left rfl]
        rfl

end JsProof.JSCert.Registered.ArrayTransfer
