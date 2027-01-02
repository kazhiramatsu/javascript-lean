import FlowVariableFrameSlots
import FlowGeneratorMetaCreate

/-!
Both branches declare the same variable, but only the selected
function is allocated. Its free name is resolved on invocation in
the object produced by the assignment to the function variable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableFrameComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key)
open Values (Text)
open GeneratorMeta (V key ascii num flag truth)
open VariableFrame (x y z other stringValue conditional Choices Pair Round Chain Selection)
open FunctionResolutionComposition (fill fill_eq self self_eq accessing)
open EvalObject (put put_eq)
variable {p : VariableFrame.Program} {strict : Bool} {g t : Object} {v : V}

open VariableFrame (Closure)

def prepare (p : Selection) : Code Object Unit :=
  (fill false [key "THERE",key "HERE",key "__func",key "__func"]).bind fun _ =>
    (put (key "THERE") (stringValue p.there)).bind fun _ =>
      put (key "HERE") (stringValue p.here)

theorem prepare_eq (p) : store (prepare p) {} = VariableFrame.begin p := by
  rw [prepare,store_prefix (fill_eq ..),VariableFrame.begin]
  exact store_after (put_eq ..) (fun _ => put_eq ..)

def closure (test : Bool) : Code Object Closure :=
  let initial : GeneratorMeta.World := {helpers := .plain}
  (isolate initial (GeneratorMetaComposition.ordinary "__func")).bind fun out =>
    .done ⟨out.1,out.2,if test then "HERE" else "THERE"⟩

theorem closure_eq (test g) :
    effect (closure test) g = some (VariableFrame.choose test,g) := by
  unfold closure
  rw [sequence,isolate_eq,GeneratorMetaComposition.ordinary_eq]
  cases test <;> rfl

def invoke (f : Closure) : Code Object V :=
  (load "__func").bind fun
  | .object i => require (i = f.created) <|
    match f.store.role i with
    | .ordinary => load f.free
    | _ => .blocked "not an ordinary function"
  | _ => .blocked "callee is primitive"

theorem invoke_eq (f g) :
    effect (invoke f) g = (VariableFrame.invoke f g).map (fun v => (v,g)) := by
  rw [invoke,accessing (load_eq ..),VariableFrame.invoke]
  cases VariableFrame.lookup g "__func" with
  | none => rfl
  | some value =>
    cases value with
    | object i =>
      dsimp only [Bind.bind,Option.bind]
      rw [require_eq]
      cases (guard (i = f.created) : Option Unit) with
      | none => rfl
      | some u =>
        cases f.store.role i with
        | ordinary => exact load_eq ..
        | _ => rfl
    | _ => rfl

def selection (p : Selection) : Code Object Unit :=
  (prepare p).bind fun _ =>
    (load "__func").bind fun prior =>
      require (prior = .undef) <|
        (closure p.test).bind fun f =>
          (put (key "__func") (.object f.created)).bind fun _ =>
            (invoke f).bind fun seen => (load "HERE").bind fun expected =>
              require (seen = expected) (.done ())

theorem selection_eq (p) : store (selection p) {} = VariableFrame.runSelection p := by
  rw [selection,VariableFrame.runSelection]
  apply store_after (prepare_eq ..)
  intro g
  apply seeing; intro prior
  rw [store_require]
  apply continue_eq; intro _
  rw [store_continue (closure_eq ..)]
  apply store_after (put_eq ..); intro t
  rw [store_bind,invoke_eq]
  rcases VariableFrame.invoke (VariableFrame.choose p.test) t with _|seen
  · rfl
  dsimp only [Option.map,Bind.bind,Option.bind]
  apply seeing;intro value
  rw [store_require]
  exact continue_eq (fun _ => rfl)

end JsProof.Test262.VariableFrameComposition
