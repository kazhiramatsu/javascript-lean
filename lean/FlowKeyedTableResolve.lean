import FlowKeyedTableBuild

/-!
Locate either a method value or the size getter. Borrowing via
Function.prototype.call checks the borrowed function's call
property and then resolves the supplied this binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedTableComposition
open Values Objects Flow.Linear KeyedTable
open GeneratorMeta (V key flag num)
open Keyed (Method)
open KeyedGate (Trace)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {out : Reply} {args : List V}
  {b : Brand} {target : Target} {m : Method} {c : Call} {e : KeyedTable.Expr}
  {xs ys : List Command} {p : KeyedTable.Program} {strict : Bool}


def method (s : KeyedTable.State) (id : ObjectId) (b : Brand) (m : Method) : Query.Op Unit :=
  if m = .size then
    fetch (Objects.search s.heap id (key "size") s.heap.nodes.length) fun hit =>
      insist (decide (hit = some (getter b))) (.done ())
  else expect s.heap id (key m.label) (.object (fn b m))

theorem method_eq (s : KeyedTable.State) (id : ObjectId) (b : Brand) (m : Method) :
    Query.eval (method s id b m) = locate s id b m := by
  rw [method,locate]
  split
  · rw [Query.lookup]
    apply continue_eq
    intro hit
    rw [Query.test]
    cases decide (hit = some (getter b)) <;> rfl
  · exact expect_eq ..

def thisArg (s : KeyedTable.State) (id : ObjectId) (b : Brand) (m : Method) :
    Option String → Query.Op ObjectId
  | none => .done id
  | some x =>
    insist (decide (m ≠ .size)) <|
    (expect s.heap (fn b m) (key "call") (.object callId)).bind fun _ =>
      fetch (bound s x) .done

theorem this_eq (s : KeyedTable.State) (id : ObjectId) (b : Brand) (m : Method) (x : Option String) :
    Query.eval (thisArg s id b m x) = receiver s id b m x := by
  cases x with
  | none => rfl
  | some name =>
    rw [thisArg,Query.test,receiver]
    apply continue_eq
    intro _
    rw [Query.bind,expect_eq]
    apply continue_eq
    intro _;exact Query.read _

def targetOf (s : KeyedTable.State) (id : ObjectId) (c : Call) : Query.Op Target :=
  fetch (owner s id) fun b =>
    insist (Method.supported b c.method) <|
    (method s id b c.method).bind fun _ =>
    (thisArg s id b c.method c.explicitThis).bind fun receiver => .done ⟨b,receiver⟩

theorem target_eq (s : KeyedTable.State) (id : ObjectId) (c : Call) :
    Query.eval (targetOf s id c) = select s id c := by
  rw [targetOf,Query.lookup,select]
  apply continue_eq
  intro b
  rw [Query.test]
  apply continue_eq
  intro _
  rw [Query.bind,method_eq]
  apply continue_eq
  intro _
  rw [Query.bind,this_eq];rfl

theorem selected : Trace (targetOf s i c) () target () ↔ Selected s i c target := by
  rw [Trace,Query.trace,target_eq,select_iff]

end JsProof.Test262.KeyedTableComposition
