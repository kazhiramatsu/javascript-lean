import FlowAnnexEvalAction
import FlowAnnexConflictFile
import Test262AnnexBindingReadback

/-!
The two global snapshot slots are separate from the eval environment
in this projection. Write them in source order. Read back both values
from the resulting object before returning the restored caller and
the exact descriptor table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexBindingComposition
open Objects Flow.Linear AnnexBinding
open AnnexEval (State Home V Form Block Literal)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {home : Home} {form : Form} {s t : State} {x y : V} {strict : Bool} {n : Nat}


open AnnexEvalComposition (overwrite overwrite_eq readOwn readOwn_eq evaluate evaluate_eq)
open AnnexConflictComposition (release release_iff)

abbrev Seen := Object × List V

def pair (out : Output) : Seen × State := ((out.captured,out.values),out.scope)

def writeSlots (second : String) (x y : V) :=
  (overwrite "init" x).bind fun _ => overwrite second y

theorem writeSlots_eq (second : String) (x y : V) :
    store (writeSlots second x y) (twoSlots second) = snapshot second x y := by
  rw [writeSlots,store_then,overwrite_eq,AnnexBinding.snapshot]
  exact continue_eq (overwrite_eq second y)

def capture (second : String) (x y : V) : Code Object (V × V) :=
  (writeSlots second x y).bind fun _ =>
    (readOwn "init").bind fun a => (readOwn second).bind fun b => .done (a,b)

theorem capture_eq (second : String) (x y : V) :
    effect (capture second x y) (twoSlots second) = (do
      let g ← snapshot second x y
      let a ← AnnexEval.own g "init"
      let b ← AnnexEval.own g second
      pure ((a,b),g) : Option ((V × V) × Object)) := by
  rw [capture,resume,writeSlots_eq]
  apply continue_eq
  intro g
  rw [sequence,readOwn_eq]
  cases AnnexEval.own g "init" with
  | none => rfl
  | some a =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [sequence,readOwn_eq]
    cases AnnexEval.own g second <;> rfl

def two (second : String) (x y : V) (inspectType : Bool) : Code State Seen :=
  (isolate (twoSlots second) (capture second x y)).bind fun out =>
    (evaluate out.1.2 (if inspectType then .functionType else .identity)).bind fun v =>
      (release .caller).bind fun _ => .done (out.2,[out.1.1,v])

theorem two_eq (second : String) (x y : V) (inspectType : Bool) (s : State) :
    effect (two second x y inspectType) s =
      (AnnexBinding.two s second x y inspectType).map pair := by
  rw [two,sequence,isolate_eq,capture_eq,AnnexBinding.two]
  cases snapshot second x y with
  | none => rfl
  | some g =>
    dsimp only [Bind.bind,Option.bind]
    cases AnnexEval.own g "init" with
    | none => rfl
    | some a =>
      dsimp only [Bind.bind,Option.bind]
      cases AnnexEval.own g second with
      | none => rfl
      | some b =>
        dsimp only [Bind.bind,Option.bind,Pure.pure,Option.map]
        rw [sequence,evaluate_eq]
        cases AnnexEval.evaluate s b (if inspectType then .functionType else .identity) <;> rfl

theorem readback {second : String} {inspectType : Bool} {g : Object} {vs : List V} :
    Trace (two second x y inspectType) s (g,vs) t ↔
      AnnexBinding.two s second x y inspectType = some ⟨t,g,vs⟩ := by
  rw [Trace,trace_iff,two_eq]
  cases AnnexBinding.two s second x y inspectType with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some out =>
    cases out
    constructor <;> intro ok <;> cases ok <;> rfl

end JsProof.Test262.AnnexBindingComposition
