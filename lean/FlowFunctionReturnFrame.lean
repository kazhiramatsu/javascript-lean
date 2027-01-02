import FlowFunctionNewCreate
import FlowReturnFlowCall
import FlowLinearQuery
import Test262FunctionReturn

/-!
An ordinary activation executes with its own argument mapping and lexical environment. A returned closure keeps the captured names. Writes to a formal are visible in the same activation and leave its caller's register file intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionReturnComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Closure Mode Env enter reject setup readAt putAt)
variable {A B : Type} {h t u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionReturn.Program}

def replace (name : String) (x : V) : Code Frame V := .read fun f =>
  .write (f.assign name x) (.done x)

def invokeCode : FunctionReturn.Code → Code Frame V
  | .constant v => .done v
  | .identity => .read fun f => .done (f.argument 0)
  | .closed name => .read fun f => fetch (f.get name) .done
  | .step => .read fun f => fetch (f.get "arg") fun v =>
      fetch (LexicalInit.plusOne v) (replace "arg")
  | .append suffix => .read fun f => fetch (f.get "arg") fun
    | .primitive (.text s) => replace "arg" (.primitive (.text (s ++ suffix)))
    | _ => .blocked "non-text argument"

def entry (c : Closure) (xs : List V) := enter c.strict c.code.names xs c.captured

theorem invokeCode_eq (c : Closure) (xs : List V) :
    effect (invokeCode c.code) (entry c xs) = c.run xs := by
  unfold Closure.run
  generalize fdef : enter c.strict c.code.names xs c.captured = f
  have e : entry c xs = f := fdef
  rw [e]
  dsimp only
  cases c.code with
  | constant _ | identity => rfl
  | closed n =>
    dsimp only [invokeCode,effect]
    cases f.get n <;> rfl
  | step =>
    dsimp only [invokeCode,effect]
    cases f.get "arg" with
    | none => rfl
    | some v =>
      dsimp only [Bind.bind,Option.bind,fetch]
      cases LexicalInit.plusOne v <;> rfl
  | append s =>
    dsimp only [invokeCode,effect]
    cases f.get "arg" with
    | none => rfl
    | some v =>
      cases v with
      | primitive d => cases d <;> rfl
      | _ => rfl

def invoke (i : ObjectId) (xs : List V) : Code World V := .read fun h =>
  fetch (FunctionReturn.bodyAt i h.extra.functions) fun c =>
    (isolate (entry c xs) (invokeCode c.code)).bind fun result => .done result.1

theorem invoke_eq (i xs) (h : World) :
    effect (invoke i xs) h = (FunctionReturn.invoke h i xs).map (fun v => (v,h)) := by
  rw [invoke,effect,FunctionReturn.invoke]
  cases FunctionReturn.bodyAt i h.extra.functions with
  | none => rfl
  | some c =>
    dsimp only [fetch,Bind.bind,Option.bind]
    rw [sequence,isolate_eq,invokeCode_eq]
    cases c.run xs <;> rfl

theorem called_iff {xs} :
    Trace (invoke i xs) h x t ↔
      ∃ c f, FunctionReturn.bodyAt i h.extra.functions = some c ∧
        Trace (invokeCode c.code) (entry c xs) x f ∧ t = h := by
  rw [Trace,trace_iff,invoke_eq,FunctionReturn.invoke]
  constructor
  · cases hit : FunctionReturn.bodyAt i h.extra.functions with
    | none => intro err; cases err
    | some c =>
      dsimp only [Bind.bind,Option.bind]
      rcases ran : c.run xs with _|⟨v,f⟩
      · intro err; cases err
      · intro ok; cases ok
        exact ⟨c,f,rfl,trace_iff.mpr ((invokeCode_eq c xs).trans ran),rfl⟩
  · rintro ⟨c,f,hit,ran,rfl⟩
    rw [hit]
    dsimp only [Bind.bind,Option.bind]
    rw [← invokeCode_eq,trace_iff.mp ran]
    rfl

end JsProof.Test262.FunctionReturnComposition
