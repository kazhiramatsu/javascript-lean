import FlowKeyedReceiverMetadata
import FlowKeyedTableEval

/-!
A direct new expression first resolves the member and evaluates
its arguments in the state produced by construction. It only then
observes the constructor gate. An arrow is allocated but never invoked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedInsertComposition
open Values Objects Flow.Linear KeyedInsert
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Reply Leaf Base)
open KeyedTableComposition (expect)
open KeyedShape (Helper)
open KeyedGate (Trace)
open KeyedProbe (discard)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {site : Site} {c : Claim}
  {xs ys : List Command} {p : KeyedInsert.Program} {use : Helper} {strict : Bool}


open KeyedTableComposition (atom atom_eq constructPlan allocateObject)
abbrev Plan := Code KeyedTable.State

def argument : Argument → Plan V
  | .leaf x => atom x
  | .arrow _ => allocateObject (ObjectBox.functionObject 0)

theorem argument_eq (a : Argument) (s : KeyedTable.State) :
    effect (argument a) s = evaluate s a := by
  cases a with
  | leaf => exact atom_eq ..
  | arrow => rfl

def arguments : ListExpr → Plan (List V)
  | .empty => .done []
  | .pair k a => (atom k).bind fun x => (argument a).bind fun v => .done [x,v]

theorem arguments_eq (args : ListExpr) (s : KeyedTable.State) :
    effect (arguments args) s = KeyedInsert.arguments s args := by
  cases args with
  | empty => rfl
  | pair =>
    rw [arguments,Flow.Linear.sequence,atom_eq,KeyedInsert.arguments]
    apply continue_eq;rintro ⟨x,t⟩
    dsimp only
    rw [Flow.Linear.sequence,argument_eq]
    rfl

theorem arguments_iff {vs : List V} {args : ListExpr} :
    Trace (arguments args) s vs t ↔ Arguments s vs t args := by
  rw [Trace,trace_iff,arguments_eq]
  refine ⟨arguments_sound,?_⟩
  intro ok
  cases args with
  | empty => obtain ⟨rfl,rfl⟩ := ok;rfl
  | pair =>
    obtain ⟨x,u,v,first,second,rfl⟩ := ok
    exact repack first (repack second rfl)

def construct (a : Site) (answer : Bool) (args : ListExpr) : Query.Op Unit :=
  (locate a).bind fun _ =>
  insist (decide (Constructors.isConstructor a.capability = answer)) <|
  (isolate initial (constructPlan (.direct a.owner.kind) .omit)).bind fun
    | (.object i,t) =>
      (expect t.heap i a.property (.object a.id)).bind fun _ =>
      (isolate t (arguments args)).bind fun _ =>
        insist (!Constructors.isConstructor a.capability) (.done ())
    | _ => .blocked "expected a collection"

theorem construct_eq (a : Site) (answer : Bool) (args : ListExpr) :
    Query.eval (construct a answer args) = newMethod a answer args := by
  rw [construct,locate,Query.bind,Query.bind,KeyedTableComposition.expect_eq,newMethod]
  cases KeyedTable.verifyRead realm (KeyedTable.ctor a.owner.kind) (key "prototype") (.object a.proto) with
  | none => rfl
  | some _ =>
    dsimp only [Bind.bind,Option.bind]
    rw [KeyedTableComposition.expect_eq]
    apply continue_eq;intro _
    rw [Query.test]
    apply continue_eq;intro _
    rw [Query.bind,Query.run,KeyedTableComposition.construct_eq]
    apply continue_eq;rintro ⟨v,t⟩
    cases v with
    | object i =>
      dsimp only
      rw [Query.bind,KeyedTableComposition.expect_eq]
      apply continue_eq;intro _
      rw [Query.bind,Query.run,arguments_eq]
      apply continue_eq;intro _
      rfl
    | _ => rfl

theorem construct_iff {answer : Bool} {args : ListExpr} :
    Query.eval (construct site answer args) = some () ↔ NewMethod site answer args := by
  rw [construct_eq]
  refine ⟨construct_sound,?_⟩
  rintro ⟨proto,method,helper,i,u,vs,z,made,got,inputs,_⟩
  have eq := Constructors.helper_exact helper
  subst answer
  have evaluated := arguments_iff.mpr inputs
  rw [Trace,trace_iff,arguments_eq] at evaluated
  exact repack (KeyedTable.verify_iff.mpr proto) (repack (KeyedTable.verify_iff.mpr method)
    (repack (x := ()) rfl (repack (KeyedTable.construct_iff.mpr made)
      (repack (KeyedTable.verify_iff.mpr got) (repack evaluated rfl)))))

end JsProof.Test262.KeyedInsertComposition
