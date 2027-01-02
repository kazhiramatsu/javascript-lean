import FlowFunctionNewSurface

/-!
Ordinary data definitions in an object literal bypass assignment.
Calling the method reads the property twice with the same receiver.
A primitive prototype instead selects the intrinsic fallback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNewComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionNew (Form Store Reading Mode string)
variable {S : Type} {h t u : Heap S} {call : Calls S} {i j : ObjectId}
  {x y : V} {mode : Mode} {p : FunctionNew.Program}
open FunctionNew (start prepared born factory Accessor.withBoth)
open FunctionNew.Run (typeName present)
open EvalBaseComposition (construct construct_iff)

def inheritField (call : Calls Unit) (f : Form) (x : V) : Code Store Answers :=
  (field call f x).bind fun id =>
    (contains id 5).bind fun above =>
      (read call id (key "type") 2).bind fun got =>
        .done [.scalar (flag above),.scalar got]

def noncallable (call : Calls Unit) (x : V) : Code Store Answers :=
  (field call .declaration x).bind fun id => .read fun h =>
    match FunctionNew.requireCall [1,2,3,5,7] id h with
    | (.typeError,post) => .write post (.done [.typeError])
    | _ => .blocked "unexpected callability"

def fallback (call : Calls Unit) (n : Nat) : Code Store Answers :=
  (ordinary "__FACTORY" 0).bind fun id =>
    (put call id (key "prototype") (num n) 1).bind fun _ =>
      (read call id (key "prototype") 1).bind fun proto =>
        (construct call emptyBody 0 id 1).bind fun
        | .normal (.object i) =>
          fetch (typeName [1,2,3,5] proto) fun tag =>
            (contains i 0).bind fun parent => .done [.scalar tag,.scalar (flag parent)]
        | _ => .blocked "missing receiver"

def data (i : ObjectId) (name : String) (v : V) : Code (Heap S) Unit := .read fun h =>
  fetch (h.node i) fun o => .write (h.setNode i (o.put (key name) (.fresh v))) (.done ())

theorem data_eq {o} (node : h.node i = some o) (name v) :
    store (data i name v) h = some (FunctionNew.dataAt h i name v true) := by
  rw [data,store_read,FunctionNew.dataAt,node];rfl

def literal (v : V) : Code Store ObjectId :=
  (EvalBaseComposition.fresh {prototype := some 0}).bind fun obj =>
    (data obj "shape" v).bind fun _ =>
      (ordinary "printShape" 0).bind fun f =>
        (data obj "printShape" (.object f)).bind fun _ => .done obj

def method (call : Calls Unit) (v : V) : Code Store Answers :=
  (ordinary "__FACTORY" 0).bind fun id =>
    (literal v).bind fun proto =>
      (spawn call id (.object proto)).bind fun i =>
        (read call i (key "printShape") 2).bind fun seen =>
          (read call i (key "printShape") 2).bind fun fn =>
            require (fn = .object 8) <|
              (read call i (key "shape") 2).bind fun got => .done [.scalar (flag (present seen)),.scalar got]

theorem inherited (call f x) :
    effect (inheritField call f x) start = some ([.scalar (flag true),.scalar x],born f x) := by
  have made := allocated call f x
  obtain ⟨parent,get,_⟩ := lineage made
  rw [inheritField,sequence,trace_iff.mp made]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,trace_iff.mp parent]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,trace_iff.mp get];rfl

theorem rejected (call x) :
    effect (noncallable call x) start = some ([.typeError],born .declaration x) := rfl

theorem fallback_eq (call n) :
    effect (fallback call n) start = some ([.scalar (str "number"),.scalar (flag true)],
      FunctionNew.fromRoot (num n)) := rfl

theorem literal_eq (v) :
    effect (literal v) (prepared "__FACTORY") = some (6,FunctionNew.shapeLiteral v) := rfl

theorem method_eq (call v) :
    effect (method call v) start = some ([.scalar (flag true),.scalar v],FunctionNew.device v) :=
  rfl

end JsProof.Test262.FunctionNewComposition
