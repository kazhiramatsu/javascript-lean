import JModelAssignArrayRange

/-! Evaluate all source expressions left to right. Later allocations
extend the list of arrays and cannot unbrand the selected target. -/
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

open Test262.ArrayAssignments (Input arguments arrayObject ordinary)
open Flow.Events (compile)
variable {items : List Input} {vs : List V}

def input : Input → Code ObjectId
  | .array vs => .read fun h =>
    let (id,t) := h.allocate (arrayObject vs)
    .write t <| .read fun u =>
      .write {u with extra := {u.extra with arrays := id :: u.extra.arrays}} (.done id)
  | .object ps => .read fun h =>
    let (id,t) := h.allocate (ordinary ps)
    .write t (.done id)
  | .named name => .read fun h => fetch (named h name) .done

theorem input_effect (x h) : effect (input x) h = Input.eval h x := by
  cases x with
  | named name => rw [input,effect,Input.eval]; cases named h name <;> rfl
  | _ => rfl

def arg (x : Input) : Code V :=
  (input x).bind fun id => .done (.object id)

theorem values (xs h) : effect (compile arg xs) h = arguments h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [compile,arg,sequence,sequence,input_effect,arguments]
    cases x.eval h with
    | none => rfl
    | some p =>
      obtain ⟨id,t⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
      rw [sequence,ih]
      cases arguments t xs <;> rfl

theorem input_brand {x id} (mark : isArray h i = true)
    (run : Input.eval h x = some (id,t)) : isArray t i = true := by
  cases x with
  | array vs =>
    cases run
    change (h.nodes.length :: h.extra.arrays).contains i = true
    unfold isArray at mark
    rw [List.contains_cons,mark]
    exact Bool.or_true _
  | object => cases run; exact mark
  | named n =>
    rw [Input.eval] at run
    cases name : named h n <;> rw [name] at run <;> cases run
    exact mark

theorem args_brand (mark : isArray h i = true)
    (prep : arguments h items = some (vs,t)) : isArray t i = true := by
  induction items generalizing h vs with
  | nil => cases prep; exact mark
  | cons x xs ih =>
    dsimp only [arguments,Option.bind_eq_bind] at prep
    rw [Objects.Assign.bind_some_iff] at prep
    obtain ⟨⟨id,u⟩,first,tail⟩ := prep
    dsimp only at tail
    rw [Objects.Assign.bind_some_iff] at tail
    obtain ⟨⟨rest,_⟩,args,eq⟩ := tail
    cases eq
    exact ih (input_brand mark first) args

def prepare (items : List Input) : Code (ObjectId × List V) :=
  .read fun h => fetch (named h "target") fun id =>
    insist (isArray h id) <|
      (compile arg items).bind fun vs => .done (id,vs)

theorem prepared :
    Runs machine (prepare items) h (i,vs) t ↔
      Test262.ArrayAssignments.prepare h items = some (i,vs,t) := by
  rw [runs_iff,prepare,effect,Test262.ArrayAssignments.prepare]
  cases named h "target" with
  | none => constructor <;> intro eq <;> cases eq
  | some j =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases isArray h j with
    | false => constructor <;> intro eq <;> cases eq
    | true =>
      rw [insist,ite_eq_left rfl,sequence,values]
      cases arguments h items with
      | none => constructor <;> intro eq <;> cases eq
      | some p => cases p; constructor <;> intro eq <;> cases eq <;> rfl

theorem prepared_brand (run : Runs machine (prepare items) h (i,vs) t) :
    named h "target" = some i ∧ isArray h i = true ∧
    Runs machine (compile arg items) h vs t ∧ isArray t i = true := by
  have ordered := prepared.mp run
  rw [Test262.ArrayAssignments.prepare] at ordered
  cases name : named h "target" with
  | none => rw [name] at ordered; cases ordered
  | some j =>
    rw [name] at ordered
    dsimp only [Option.bind_eq_bind,Option.bind_some] at ordered
    cases mark : isArray h j with
    | false => rw [mark] at ordered; cases ordered
    | true =>
      rw [mark] at ordered
      cases eq : arguments h items <;> rw [eq] at ordered
      · cases ordered
      · rename_i p
        cases p
        cases ordered
        exact ⟨rfl,mark,runs_iff.mpr ((values _ _).trans eq),args_brand mark eq⟩

end JsProof.JSCert.Registered.ArrayTransfer
