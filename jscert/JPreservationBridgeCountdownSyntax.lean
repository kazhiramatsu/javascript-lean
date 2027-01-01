import JPreservationBridgeMutableRead
import JPreservationNumericWhile
import JPreservationNumericPrivate

/-!
A compound decrement guards a while-loop. Keep the declaration and the
prior value as distinct statements in the legacy tree. CompletionFlow
stores the same initial assignment in the script's setup field.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

structure Program where
  name : String
  valid : Values.Text.Representable (GeneratorMeta.ascii name)
  prior : Constant
  body : Segment
  progress : body.mark.mode ≠ .stop

def Program.word (p : Program) := GeneratorMeta.ascii p.name
def Program.key (p : Program) := units p.word
theorem Program.named (p : Program) : Name p.key := ⟨_,rfl,p.valid⟩
def Program.label (p : Program) : E .t_string := ⟨p.key,p.named.typed⟩

def Program.old (p : Program) := p.body.mark.value.getD p.prior.value
def Program.modern (p : Program) := p.body.mark.value.getD .undef

def Program.statement (p : Program) : Statement :=
  .loop .none (.subtractOne p.name) .none (.block p.body.items)

def Program.flow (p : Program) : Completions.Flow.Script :=
  ⟨[p.name],.assign p.name (.num 2),.block [.value p.prior.value,p.statement]⟩

def Program.spelling (p : Program) : List Lexeme :=
  [.word "var",.word p.name,.eq,.number 2,.semi,p.prior.token,.semi,
    .word "while",.lp,.word p.name,.word "-=",.number 1,.rp,.lc] ++ p.body.words ++ [.rc]

def Program.term (p : Program) (labs : T) :=
  Loop.loop labs (Numeric.subtractOne p.key) (Sequence.block p.body.terms)

def Program.items (p : Program) (labs : T) :=
  [Numeric.declare p.key (.ofNat 2),Series.evaluate p.prior.term,p.term labs]

def Program.raw (p : Program) := p.items nilV
def Program.code (p : Program) := p.items Loop.plain

theorem Program.continues (p : Program) :
    Loop.mode Loop.plain p.body.mark.result = .again ∧ p.body.mark.completion.proceed [] = true := by
  rw [Mark.result,Mark.completion]
  cases h : p.body.mark.mode with
  | ordinary | more => exact ⟨rfl,rfl⟩
  | stop => exact False.elim (p.progress h)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
