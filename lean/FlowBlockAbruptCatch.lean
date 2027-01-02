import FlowTryFlowRun
import FlowReturnFlowCall
import FlowIfChoiceConditional
import Test262BlockAbrupt

/-!
A nested block logs its exit even on a throw. The first thrown literal
skips every remaining statement. Bind the exception before comparing
it, then execute only the selected diagnostic branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockAbruptComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open ForOf.Lexical (Atom)
open Completions (Scalar)
open ReturnFlowComposition (follow follow_eq)
open TryFlowComposition (Implements protect protect_eq)
open BlockAbrupt (Body Log Test Entry)
variable {s t : Log} {b : Body} {v : Scalar} {ts ys : List Test} {p : BlockAbrupt.Program}

abbrev Work := Code Log (TryFlow.Result Atom)

def body : Body → Work
  | .literal x => .read fun log => .write (.raised x :: log) (.done (.thrown (.primitive x.datum)))
  | .block inner => .read fun log => .write (.openBlock :: log)
      ((body inner).bind fun result => .read fun out =>
        .write (.closeBlock :: out) (.done result))
  | .more left right => follow (body left) (body right)

theorem body_eq (b : Body) : Implements (body b) b.eval := by
  induction b with
  | literal => intro s;rfl
  | block inner ih =>
    intro s
    rw [body,effect,effect,sequence,ih]
    rfl
  | more a b ha hb => exact follow_eq ha hb

theorem first_only (b : Body) (s) (tail : Work) :
    Trace (follow (body b) tail) s (.thrown (.primitive b.first.datum)) (b.path s) :=
  bind_iff.mpr ⟨_,_,trace_iff.mpr ((body_eq b s).trans (BlockAbrupt.first_only b s)),
    done_iff.mpr ⟨rfl,rfl⟩⟩

def diagnostic : Work :=
  .read fun log => .write (.failed :: log) (.done (.thrown (.object 0)))

def compare (got : Atom) (v : Scalar) : Code Log (Except Atom Atom) :=
  .read fun log => .write (.bound got :: log) (.read fun entered =>
    let matched := GeneratorMeta.strict got (.primitive v.datum)
    .write (.checked matched :: entered) (.done (.ok (.primitive (.flag (!matched))))))

def rescue (v : Scalar) (got : Atom) : Work :=
  IfChoiceComposition.select .undef Objects.Properties.truthy (compare got v) diagnostic
    (.done (.normal none))

theorem rescue_eq (v got) : Implements (rescue v got) (BlockAbrupt.handler v got) := by
  intro s
  exact IfChoiceComposition.select_eq (test := BlockAbrupt.notEqual got v)
    (yes := BlockAbrupt.diagnostics) (no := TryFlow.empty)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) .undef Objects.Properties.truthy s

def statement (b : Body) (v : Scalar) :=
  protect .undef (follow (body b) diagnostic) (some (rescue v)) none

theorem statement_eq (b v) : Implements (statement b v) (BlockAbrupt.statement b v) := by
  intro s
  apply protect_eq
  · exact follow_eq (body_eq b) (fun _ => rfl)
  · exact rescue_eq v
  · exact trivial

theorem rejected (mismatch : BlockAbrupt.agrees b v = false) (s) :
    Trace (statement b v) s (.thrown (.object 0)) (.failed :: BlockAbrupt.seen b false s) :=
  trace_iff.mpr ((statement_eq ..).trans (TryFlow.run_iff.mpr (BlockAbrupt.agrees_false mismatch s)))

end JsProof.Test262.BlockAbruptComposition
