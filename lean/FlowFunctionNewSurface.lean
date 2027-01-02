import FlowFunctionNewPrototype
import FlowForInWalk

/-!
The metadata path checks the result of the actual prototype lookup,
examines the back pointer and then enumerates the prototype. The
length and lineage scenarios retain the second fresh pair.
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

abbrev Answers := List Reading

def metadata (call : Calls Unit) (form : Form) : Code Store Answers :=
  (ordinary form.localName 0).bind fun id =>
    (read call id (key "prototype") 1).bind fun
    | .object proto =>
      fetch (typeName [1,2,3,5] (.object proto)) fun tag =>
        (read call proto (key "constructor") 1).bind fun
        | .object back =>
          (Flow.ForInLoop.walk (Flow.ForInLoop.compile Objects.ForIn.still)
            6 (Objects.ForIn.start proto)).bind fun
          | [] => .done [.scalar tag,.scalar (flag (back == id)),.scalar (flag false)]
          | _ => .blocked "unexpected enumeration"
        | _ => .blocked "constructor property is not an object"
    | _ => .blocked "missing ordinary prototype"

def created (call : Calls Unit) : Code Store Answers :=
  (ordinary "__func" 0).bind fun i =>
    (read call i (key "prototype") 1).bind fun v => .done [.scalar (flag (present v))]

def arity (call : Calls Unit) : Code Store Answers :=
  (ordinary "__func" 0).bind fun i =>
    (ordinary "__gunc" 3).bind fun j =>
      (read call i (key "length") 1).bind fun a =>
        (read call j (key "length") 1).bind fun b => .done [.scalar a,.scalar b]

def parents : Code Store Answers :=
  (ordinary "__func" 0).bind fun i =>
    (contains i 1).bind fun first =>
      (ordinary "__gunc" 0).bind fun j =>
        (contains j 1).bind fun second =>
          .done [.scalar (flag first),.scalar (flag second)]

theorem meta_eq (call f) :
    effect (metadata call f) start =
      some ([.scalar (str "object"),.scalar (flag true),.scalar (flag false)],prepared f.localName) :=
  rfl

theorem created_eq (call) :
    effect (created call) start = some ([.scalar (flag true)],prepared "__func") := rfl

theorem arity_eq (call) :
    effect (arity call) start = some ([.scalar (num 0),.scalar (num 3)],
      (FunctionNew.ordinary (prepared "__func") "__gunc" 3).2) := rfl

theorem parents_eq :
    effect parents start = some ([.scalar (flag true),.scalar (flag true)],
      (FunctionNew.ordinary (prepared "__func") "__gunc" 0).2) := rfl

end JsProof.Test262.FunctionNewComposition
