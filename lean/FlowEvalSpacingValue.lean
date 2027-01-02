import FlowClassicForEmptyCell
import FlowEvalTransfer
import FlowAnnexIterationPull
import Test262EvalSpacing

/-!
Resolve Number and POSITIVE_INFINITY by two distinct ordinary reads,
including the object produced by the first. Variable initialization
uses a shared lexical store and writes only its projected global back.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalSpacingComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Values (Text)
open GeneratorMeta (V num key)
open ClassicForDeep (Cell)
open ClassicForEmpty (evalVar)
open EvalSpacing (Term Site infinity engine written)
open AccessorCatalogue (realm callable)
variable {call : Objects.Calls Unit} {s t u : Cell} {strict : Bool} {text : Text}
  {c : EvalResult.Completion} {q : Site} {qs rs : List Site}

def field (call : Objects.Calls Unit) : Code (Objects.Heap Unit) V :=
  (AnnexIteration.read call 0 (key "Number") (.object 0) 4).bind fun
  | .normal (.object i) =>
    (AnnexIteration.read call i (key "POSITIVE_INFINITY") (.object i) 4).bind fun
      | .normal value => .done value
      | _ => .blocked "failed constant lookup"
  | _ => .blocked "expected Number object"

theorem field_iff {v h} :
    Trace (field call) realm v h ↔ v = infinity ∧ h = realm := by
  obtain ⟨base,read⟩ := EvalSpacing.field_reads call
  have got : Trace (field call) realm infinity realm :=
    bind_iff.mpr ⟨_,_,AnnexIteration.read_iff.mpr base,
      bind_iff.mpr ⟨_,_,AnnexIteration.read_iff.mpr read,done_iff.mpr ⟨rfl,rfl⟩⟩⟩
  exact ⟨fun ran => unique ran got,fun ⟨eq,post⟩ => by cases eq; cases post; exact got⟩

def constant (call : Objects.Calls Unit) : Code Cell V :=
  (isolate realm (field call)).bind fun result => .done result.1

theorem constant_eq (call s) : effect (constant call) s = some (infinity,s) := by
  have ran : effect (field call) realm = some (infinity,realm) := trace_iff.mp
    (field_iff.mpr ⟨rfl,rfl⟩)
  rw [constant,sequence,isolate_eq,ran];rfl

def assign (strict : Bool) : Code ClassicForEmpty.Store ForOf.Scalar :=
  (ClassicForEmptyComposition.put strict (.num 0)).bind fun _ => ClassicForEmptyComposition.load

theorem assigned (strict h) : Trace (assign strict)
    ((evalVar strict h).holding (EvalSpacing.previous strict h)) (.num 0)
    ((evalVar strict h).holding (.num 0)) :=
  then_iff.mpr ⟨_,ClassicForEmptyComposition.put_iff.mpr (EvalSpacing.lookup strict h).1,
    ClassicForEmptyComposition.load_iff.mpr (EvalSpacing.lookup strict h).2⟩

def emit (call : Objects.Calls Unit) : EvalTransfer.Compiler Term Cell := fun direct strict expr =>
  insist direct <| match expr with
  | .infinity => (constant call).bind fun v => .done (.normal v)
  | .group => .done (.normal (IntrinsicType.typeOf callable (num 0)))
  | .bound => .read fun h =>
    (isolate ((evalVar strict h).holding (EvalSpacing.previous strict h)) (assign strict)).bind fun
    | (.num n,t) => .write t.global (.done (.normal (IntrinsicType.typeOf callable (num n))))
    | _ => .blocked "expected numeric x"

theorem modeled (call) : EvalTransfer.Models engine (emit call) := by
  intro direct strict expr s
  cases direct with
  | false => rfl
  | true =>
    change _ = EvalSpacing.interpret true strict expr s
    rw [EvalSpacing.interpreted]
    cases expr with
    | group => rfl
    | infinity =>
      change effect ((constant call).bind fun v => .done (.normal v : EvalResult.Completion)) s = _
      rw [sequence,constant_eq];rfl
    | bound =>
      dsimp only [emit,insist]
      rw [ite_eq_left rfl,effect,sequence,isolate_eq,trace_iff.mp (assigned strict s)];rfl

end JsProof.Test262.EvalSpacingComposition
