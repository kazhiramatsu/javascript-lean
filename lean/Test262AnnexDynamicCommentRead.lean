import Test262AnnexDynamicCommentMachine
import Test262StringLiteralScan

/-! One direct Function call or an assert.throws observation around
that call. Only closed string arguments are admitted. No line break
may separate the arrow parameters and arrow token. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.AnnexDynamicComment
open Objects.DynamicComment
open Objects.DynamicFunction (Source Prepared)
open DynamicFunction (Argument Trace Host allow Creation Code)
open Values (Text)

abbrev lexAll := StringLiteralScan.lexAll

structure Program where
  args : List Text
  expectsSyntaxError : Bool
  deriving Lean.ToExpr

def call : Lex.Tokens → Option (List Text × Lex.Tokens)
  | ⟨.word "Function",_,_⟩ :: ⟨.lp,_,_⟩ :: ⟨.text body,_,_⟩ :: ⟨.rp,_,_⟩ :: t =>
    some ([body],t)
  | ⟨.word "Function",_,_⟩ :: ⟨.lp,_,_⟩ :: ⟨.text params,_,_⟩ :: ⟨.comma,_,_⟩ ::
      ⟨.text body,_,_⟩ :: ⟨.rp,_,_⟩ :: t =>
    some ([params,body],t)
  | _ => none

def statement : Lex.Tokens → Option Program
  | ⟨.word "assert",_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word "throws",_,_⟩ :: ⟨.lp,_,_⟩ ::
      ⟨.word "SyntaxError",_,_⟩ :: ⟨.comma,_,_⟩ :: ⟨.lp,_,_⟩ :: ⟨.rp,_,_⟩ ::
      ⟨.word "=>",_,false⟩ :: t => do
    let (args,[⟨.rp,_,_⟩,⟨.semi,_,_⟩]) ← call t | none
    return ⟨args,true⟩
  | ts => do
    let (args,[⟨.semi,_,_⟩]) ← call ts | none
    return ⟨args,false⟩

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← statement ts
  guard (evaluate p.args).isSome
  return p

def expected (p : Program) := if p.expectsSyntaxError then Field.decrement else Field.empty

def check (p : Program) : Bool :=
  decide (evaluate p.args = some (expected p))

def Verified (p : Program) := Ready p.args (expected p)

theorem check_iff {p : Program} : check p = true ↔ Verified p := by
  rw [check,decide_eq_true_eq,evaluate_iff]
  rfl

theorem verified {p : Program} (ok : check p = true) : Verified p := check_iff.mp ok

theorem observation {p : Program} (ok : Verified p) :
    ∃ src t, DynamicFunction.converted initial (p.args.map argument) = some (.ok src,t) ∧
      finish allow src = some (if p.expectsSyntaxError then .syntaxError else .created empty) := by
  obtain ⟨src,t,h,f⟩ := Ready.call ok
  refine ⟨src,t,h,?_⟩
  rw [f,expected]
  cases p.expectsSyntaxError <;> rfl

end JsProof.Test262.AnnexDynamicComment
