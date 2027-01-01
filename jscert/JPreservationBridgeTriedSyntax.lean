import JPreservationNumericForFinish
import JPreservationBridgePostLegacy
import JPreservationBridgeCountdownRead

/-!
The completion-flow reader forgets catch names and the placement of
var. Keep the spelling, the modern AST and the ES5 AST together. The
counter, transfer, previous completion and throw reason are parameters.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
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


open Posted (Jump)
open Total.Heap
variable {n : Nat}

inductive Route where
  | cleanup
  | handler (reason : Constant) (key : Binder)
  | both (reason : Constant) (key : Binder)

def jump (again : Bool) : Jump := if again then .more else .stop

def Route.ast (again : Bool) : Route → T
  | .cleanup => Control.protect (block []) ((jump again).branch [])
  | .handler r k => Catch.recover (Sequence.block [Series.raise r.term]) k.key
      ((jump again).branch []) absent
  | .both r k => Catch.recover (Sequence.block [Series.raise r.term]) k.key
      (block []) (present ((jump again).branch []))

def Route.modern (again : Bool) : Route → Statement
  | .cleanup => .attempt (.block []) none (some ((jump again).body []))
  | .handler r _ => .attempt (.block [.raise r.value]) (some ((jump again).body [])) none
  | .both r _ => .attempt (.block [.raise r.value]) (some (.block []))
      (some ((jump again).body []))

def head (r : Constant) (k : Binder) : List Lexeme :=
  [.word "try",.lc,.word "throw",r.token,.semi,.rc,.word "catch",.lp,.word k.name,.rp]

def Route.spelling (again : Bool) : Route → List Lexeme
  | .cleanup => [.word "try",.lc,.rc,.word "finally"] ++ (jump again).source []
  | .handler r k => head r k ++ (jump again).source []
  | .both r k => head r k ++ [.lc,.rc,.word "finally"] ++ (jump again).source []

structure Program where
  name : String
  valid : Values.Text.Representable (GeneratorMeta.ascii name)
  prior : Constant
  route : Route
  again : Bool

def Program.word (p : Program) := GeneratorMeta.ascii p.name
def Program.key (p : Program) := units p.word
theorem Program.named (p : Program) : Name p.key := ⟨_,rfl,p.valid⟩
def Program.label (p : Program) : E .t_string := ⟨p.key,p.named.typed⟩

def Program.branch (p : Program) :=
  Branch.branch (Local.identifier p.key) (Sequence.block [p.route.ast p.again]) absent
def Program.body (p : Program) := Sequence.block [p.branch,Series.evaluate p.prior.term]
def Program.items (p : Program) (labs : T) := [Numeric.rounds p.key labs p.body]
def Program.raw (p : Program) := p.items nilV
def Program.code (p : Program) := p.items Loop.plain

def Program.statement (p : Program) : Statement :=
  .loop (.assign p.name (.num 0)) (.lessThan p.name 2) (.increment p.name)
    (.block [.choose (.variable p.name) (.block [p.route.modern p.again]) .blank,
      .value p.prior.value])

def Program.flow (p : Program) : Completions.Flow.Script :=
  ⟨[p.name],.none,.block [p.statement]⟩

def Program.spelling (p : Program) : List Lexeme :=
  [.word "for",.lp,.word "var",.word p.name,.eq,.number 0,.semi,
    .word p.name,.word "<",.number 2,.semi,.increment,.word p.name,.rp,
    .lc,.word "if",.lp,.word p.name,.rp,.lc] ++ p.route.spelling p.again ++
    [.rc,p.prior.token,.semi,.rc]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
