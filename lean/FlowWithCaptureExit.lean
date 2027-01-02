import FlowWithCaptureMutation

/-!
Unresolvable references fail on GetValue after the with record has
been removed. The catch checks the exact error. A nullish operand
cannot enter the body or execute the post-body failure signal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithCaptureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open WithCapture (Memory Store State Chain Record Action ctx make data variableSlot)
open GeneratorMeta (V key num flag)
open WithEval (globalScope environment)
open ReturnFlowComposition (follow follow_eq invoke invoke_eq)
variable {A B : Type} {s t u : State} {h g : Store} {v : V} {op : Action}

open TryFlowComposition (protect protect_eq)
open WithCapture (absent badObject assigned referenceError)
open Objects.Compound

def missing : Block := inStore fun rs =>
  (WithEvalComposition.resolve (ctx "foo") rs).bind fun
  | .normal none =>
    (WithEvalComposition.access (ctx "foo") none).bind fun
    | .throwValue err => .done (.thrown err)
    | _ => .blocked "expected thrown value"
  | _ => .blocked "expected unresolvable name"

theorem missing_eq (s) : effect missing s = WithCapture.missing s := by
  rw [missing,inStore_eq,sequence,WithEvalComposition.resolve_eq,WithCapture.missing]
  cases Env.resolve (ctx "foo") s.heap s.chain with
  | none => rfl
  | some result =>
    rcases result with ⟨out,t⟩
    rcases out with (_|_)|_|_ <;> rfl

def ensure (tag actual : V) : Block := require (actual = tag) (.done (.normal (some .undef)))

theorem ensure_eq (tag actual s) : effect (ensure tag actual) s = WithCapture.ensure tag actual s :=
  require_eq ..

def mustThrow (tag : V) (first second : Block) :=
  protect .undef (follow first second) (some (ensure tag)) none

theorem mustThrow_eq {x y : Block} {a b : Action} (first : ∀ s, effect x s = a s)
    (second : ∀ s, effect y s = b s) (tag s) :
    effect (mustThrow tag x y) s = WithCapture.mustThrow tag a b s := by
  rw [mustThrow,WithCapture.mustThrow]
  apply protect_eq (follow_eq first second)
  · exact ensure_eq tag
  · trivial

theorem nullish (x y : Block) :
    Trace (mustThrow badObject (under .undef x) y) absent (.normal (some .undef)) absent ∧
    Trace (mustThrow badObject (under (.primitive .null) x) y) absent (.normal (some .undef)) absent := by
  have ex : ∀ s, effect x s = effect x s := fun _ => rfl
  have ey : ∀ s, effect y s = effect y s := fun _ => rfl
  obtain ⟨one,two⟩ := WithCapture.nullish_bypass (effect x) (effect y)
  exact ⟨trace_iff.mpr ((mustThrow_eq (under_eq ex _) ey _ _).trans one),
    trace_iff.mpr ((mustThrow_eq (under_eq ex _) ey _ _).trans two)⟩

def outside (next : V) :=
  (normal (under (.object 1) (simple "foo" environment next))).bind fun _ =>
  normal (mustThrow referenceError missing (raise (.object 12)))

theorem outside_eq (next s) : store (outside next) s = WithCapture.outside next s := by
  rw [outside,store_then,normal_eq (under_eq (simple_eq _ _ _ _) _),WithCapture.outside]
  exact continue_eq (normal_eq (mustThrow_eq missing_eq (raise_eq (.object 12)) referenceError))

end JsProof.Test262.WithCaptureComposition
