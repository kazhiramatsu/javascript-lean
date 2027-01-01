import FlowClassSearchAccess

/-! Array writes determine the writable length before changing any
    indexed slot. Non-arrays use the ordinary prototype walk and Set. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchScripts.SearchFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset truncate)

open Flow.Linear.Gate (given found allow)

def resize (o : Object) (v : V) : Code ArrayScripts.LengthResult :=
  .read fun h => fetch (Arrays.lengthOf o) fun
  | (_,false) => .blocked "read-only array length"
  | (old,true) => fetch (ArrayScripts.toNumber h v) fun n =>
    match Arrays.asLength n with
    | none => .done .range
    | some len =>
      match Arrays.resize o old len with
      | (false,_) => .blocked "cannot truncate array"
      | (true,result) => .done (.updated result)

theorem resize_read (o v h) :
    Reads h (resize o v) (ArrayScripts.changeLength h o v) := by
  rw [Reads,resize,effect,ArrayScripts.changeLength]
  apply Reads.fetch
  rintro ⟨old,_|_⟩
  · rfl
  apply Reads.fetch
  intro n
  cases Arrays.asLength n with
  | none => rfl
  | some len =>
    dsimp only
    cases Arrays.resize o old len with
    | mk accepted result => cases accepted <;> rfl

def writeArray (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  .read fun h => fetch (h.node i) fun o =>
  if i = ArrayScripts.functionProto then
    insist (decide (k = .string (Assignments.ascii "myproperty") ∨
      k = .string (Assignments.ascii "toString"))) <|
      fetch (o.replacement k v) fun d => .write (h.setNode i (o.put k d)) (.done ())
  else insist (ArrayScripts.isArray h i) <|
    if k = Assign.lengthKey then
      (resize o v).bind fun
      | .range => .blocked "invalid length"
      | .updated after => .write (h.setNode i after) (.done ())
    else fetch (Arrays.lengthOf o) fun (n,w) =>
      match Arrays.writeElement o n w k v with
      | (false,_) => .blocked "read-only array element"
      | (true,after) => .write (h.setNode i after) (.done ())

theorem writeArray_effect (i k v h) :
    effect (writeArray i k v) h = (ArrayScripts.write h i k v).map receipt := by
  rw [writeArray,effect,ArrayScripts.write]
  apply found
  intro o
  by_cases function : i = ArrayScripts.functionProto
  · rw [ite_eq_left function,ite_eq_left function]
    apply given
    intro _
    apply found
    intro _
    rfl
  rw [ite_eq_right function,ite_eq_right function]
  apply allow
  intro _
  by_cases length : k = Assign.lengthKey
  · rw [ite_eq_left length,ite_eq_left length]
    apply Flow.Linear.Gate.after (resize_read o v h)
    intro out
    cases out <;> rfl
  rw [ite_eq_right length,ite_eq_right length]
  apply found
  rintro ⟨n,w⟩
  dsimp only
  cases Arrays.writeElement o n w k v with
  | mk accepted result => cases accepted <;> rfl

def update (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  .read fun h =>
  if ArrayScripts.isArray h i then writeArray i k v
  else (Flow.OrdinaryAccess.set fire i k v (.object i) h.nodes.length).bind fun
    | .normal true => .done ()
    | _ => .blocked "assignment failed"

theorem update_effect (i k v h) :
    effect (update i k v) h = (write h i k v).map receipt := by
  rw [update,effect,write]
  cases ArrayScripts.isArray h i with
  | true => exact writeArray_effect ..
  | false =>
    apply Flow.Linear.Gate.value
      (Flow.Linear.effect_of_implements
        (Flow.OrdinaryAccess.set_iff dispatches i k v (.object i) h.nodes.length) h)
    intro result t
    rcases result with (_|_)|_|_ <;> rfl

end JsProof.Test262.SearchScripts.SearchFlow
