import FlowGlobalConstructorNumeric
import FlowGlobalConstructorAggregate

/-!
Body execution starts after all arguments are known.
The returned payload retains the actual code, pattern, time,
or initialized bytes, even though the outer call projects the
new object to its identity. Unsupported combinations stay blocked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructorComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Number)
open Objects (Heap ObjectId)
open GeneratorMeta (V)
open Constructors (Actual Arguments)
open GlobalConstructor (Store Input Payload Created EvaluateNew)
variable {k : Builtin} {args : Input} {vs : List Actual} {n m : Nat}
  {p : GlobalConstructor.Program} {strings : Bool} {out : Objects.Completion ObjectId}

def compileEmpty : Code Nat Payload :=
  fetch (DynamicFunction.compile (Objects.DynamicFunction.separate [])) fun
  | .function code => .done (.function code)
  | .syntaxError => .blocked "empty function compilation"

def body : Builtin → List Actual → Code Nat Payload
  | .object,[] => .done .object
  | .boolean,[] => .done (.boolean false)
  | .number,[] => .done (.number .posZero)
  | .date,[.datum (.number value)] => date value
  | .regexp,[.datum (.text [])] => .done (.regexp .empty)
  | .function,[] => compileEmpty
  | .aggregate,[.array _ []] => aggregate
  | .buffer shared,[] => .done (.block shared [])
  | .buffer shared,[.datum (.number value)] => block shared value
  | _,_ => .blocked "unmodeled constructor body"

theorem compiled {payload} :
    Trace compileEmpty n payload m ↔ Created .function [] payload ∧ n = m := by
  rw [compileEmpty,GlobalConstructor.empty_body]
  constructor
  · intro ran
    obtain ⟨rfl,rfl⟩ := done_iff.mp ran
    exact ⟨.function GlobalConstructor.empty_body,rfl⟩
  · rintro ⟨made,rfl⟩
    cases made with
    | function code =>
      rw [GlobalConstructor.empty_body] at code
      cases code; exact done_iff.mpr ⟨rfl,rfl⟩

theorem body_sound {payload} (ran : Trace (body k vs) n payload m) :
    Created k vs payload ∧ n = m := by
  unfold body at ran
  split at ran
  · obtain ⟨rfl,rfl⟩ := done_iff.mp ran; exact ⟨.object,rfl⟩
  · obtain ⟨rfl,rfl⟩ := done_iff.mp ran; exact ⟨.boolean,rfl⟩
  · obtain ⟨rfl,rfl⟩ := done_iff.mp ran; exact ⟨.number,rfl⟩
  · exact date_iff.mp ran
  · obtain ⟨rfl,rfl⟩ := done_iff.mp ran; exact ⟨.regexp GlobalConstructor.empty_pattern,rfl⟩
  · exact compiled.mp ran
  · exact aggregate_iff.mp ran
  · obtain ⟨rfl,rfl⟩ := done_iff.mp ran; exact ⟨.empty,rfl⟩
  · exact block_iff.mp ran
  · rw [Trace,trace_iff] at ran; cases ran

theorem body_iff {payload} :
    Trace (body k vs) n payload m ↔ Created k vs payload ∧ n = m := by
  refine ⟨body_sound,?_⟩
  rintro ⟨made,rfl⟩
  cases made with
  | date valid => exact date_iff.mpr ⟨.date valid,rfl⟩
  | function code => exact compiled.mpr ⟨.function code,rfl⟩
  | aggregate => exact aggregated _
  | block index len valid => exact block_iff.mpr ⟨.block index len valid,rfl⟩
  | _ => exact trace_iff.mpr rfl

end JsProof.Test262.GlobalConstructorComposition
