import FlowFunctionAccessInspect
import FlowLinearGuard

/-!
A bound wrapper has neither own field. Four deliberately caught failures
form one ordered log. A newly constructed ordinary receiver follows a
different prototype chain, allowing a fresh writable own data cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAccessComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId Key Heap Calls)
open GeneratorMeta (V key flag num)
open FunctionAccess (Mode Layout Store Field Subject Log Test Query realm property
  receiver invoke readEvent writeEvent outcome)
open AnnexIteration (fire models read_eq)
variable {A B S : Type} {h t u : Store} {k : Field} {a : Layout} {f : Subject}
  {log : Log} {x : V} {p : FunctionAccess.Program} {m : Mode} {strict : Bool}

def absent (k : Field) : Code Store Unit :=
  (query k .own).bind fun v => require (v = flag false) (.done ())

theorem absent_eq (k h) : store (absent k) h =
    (do guard ((← FunctionAccess.query h k .own) = flag false);pure h) := by
  rw [absent,store_bind,query_eq]
  cases FunctionAccess.query h k .own with
  | none => rfl
  | some v =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_require];rfl

def bound : Code Store Unit :=
  (absent .caller).bind fun _ =>
  (absent .arguments).bind fun _ =>
  (getCaught .caller).bind fun _ =>
  (setCaught .caller (.object 10)).bind fun _ =>
  (getCaught .arguments).bind fun _ =>
    setCaught .arguments (.object 11)

theorem bound_eq (h) : store bound h = FunctionAccess.testBound h := by
  rw [bound,store_then,absent_eq,FunctionAccess.testBound]
  cases FunctionAccess.query h .caller .own with
  | none => rfl
  | some x =>
    dsimp only [Bind.bind,Option.bind]
    cases (guard (x = flag false) : Option Unit) with
    | none => rfl
    | some =>
      dsimp only [Bind.bind,Option.bind,Pure.pure]
      rw [store_then,absent_eq]
      cases FunctionAccess.query h .arguments .own with
      | none => rfl
      | some y =>
        dsimp only [Bind.bind,Option.bind]
        cases (guard (y = flag false) : Option Unit) with
        | none => rfl
        | some =>
          dsimp only [Bind.bind,Option.bind,Pure.pure]
          apply store_after (getCaught_eq ..);intro _
          apply store_after (setCaught_eq ..);intro _
          apply store_after (getCaught_eq ..);intro _
          exact setCaught_eq ..

theorem all_four (a : Layout) :
    Trace bound (realm a .bound) () (realm a .bound (FunctionAccess.series a)) := by
  rw [Trace,store_trace,bound_eq];exact FunctionAccess.all_four ..

def construct (k : Field) (v : V) : Code Store V :=
  (AnnexIteration.read invoke 6 (key "prototype") receiver 1).bind fun
    | .normal (.object proto) => .read fun h =>
      fetch (h.node 8) fun o => require (o.prototype = some proto) <|
      (set invoke 8 (property k) v (.object 8) 3).bind fun
        | .normal true => (AnnexIteration.read invoke 8 (property k) (.object 8) 1).bind fun
          | .normal value => .done value
          | _ => .blocked "abrupt instance read"
        | _ => .blocked "instance assignment failed"
    | _ => .blocked "constructor prototype missing"

theorem construct_eq (k v h) : effect (construct k v) h = FunctionAccess.construct h k v := by
  rw [construct,sequence,read_eq,FunctionAccess.construct]
  apply continue_eq; rintro ⟨r,s⟩
  rcases r with (_|proto|_)|_|_ <;> try rfl
  dsimp only; rw [effect]
  apply lookup_eq;intro o
  rw [require_eq]
  apply continue_eq;intro _
  rw [sequence,set_eq]
  apply continue_eq;rintro ⟨result,t⟩
  rcases result with (_|_)|_|_ <;> try rfl
  dsimp only;rw [sequence,read_eq]
  apply continue_eq; rintro ⟨reply,u⟩; cases reply <;> rfl

theorem stored (a k x) :
    Trace (construct k x) (realm a (.ordinary "foo")) x
      (FunctionAccess.assigned a "foo" k [] x) := by
  rw [Trace,trace_iff,construct_eq];exact FunctionAccess.instance_read ..

end JsProof.Test262.FunctionAccessComposition
