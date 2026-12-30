import Test262SmClassEvalPath

/-!
Read two lexical-arrow assertions in order and isolate the ordinary FunctionExpression early error, including the parameter and body split.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSyntax
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


abbrev Form := SmClassEval.Expr

abbrev lex := SmClassEval.lex

structure Program where
  constructed : Text
  direct : Text
  deriving Lean.ToExpr

def assertion (callee : List Lexeme) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.lp,.rp] ts
  let (text,t) ← textToken (← take ([.arrow] ++ callee ++ [.lp]) (← tight t))
  pure (text,← finish (← take [.rp,.rp] t))

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← assertion [.word "new",.word "Function"] ts
  let (b,[]) ← assertion [.word "eval"] t | none
  pure ⟨a,b⟩

-- Contains is a static query. It recurses into arrow bodies but never
-- into a StringLiteral operand, even when that string is passed to eval.
def contains : Form → Bool
  | .term .superCall | .term .superThenRead => true
  | .arrow e => contains e
  | _ => false

inductive Contains : Form → Prop
  | invoke : Contains (.term .superCall)
  | sequence : Contains (.term .superThenRead)
  | arrow : Contains e → Contains (.arrow e)

theorem contains_iff {e} : contains e = true ↔ Contains e := by
  induction e with
  | arrow e ih =>
    exact ⟨fun hit => .arrow (ih.mp hit),fun hit => by cases hit with | arrow h => exact ih.mpr h⟩
  | direct => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | term l =>
    cases l with
    | superCall => exact ⟨fun _ => .invoke,fun _ => rfl⟩
    | superThenRead => exact ⟨fun _ => .sequence,fun _ => rfl⟩
    | _ => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩

theorem Contains.route {e} (ok : Contains e) :
    ∃ n l, SmClassEval.Path n e l ∧ (l = .superCall ∨ l = .superThenRead) := by
  induction ok with
  | invoke => exact ⟨1,_,.term,.inl rfl⟩
  | sequence => exact ⟨1,_,.term,.inr rfl⟩
  | arrow _ ih =>
    obtain ⟨_,_,sub,yes⟩ := ih
    exact ⟨_,_,.arrow sub,yes⟩

-- A dynamic function is parsed as an ordinary FunctionExpression.
-- The one String body argument gets no formal parameters.
def body : SmStrictSyntax.Shape Form := fun _ ts => SmClassEval.scriptBody ts

def invalidFunction (s : Text) : Bool :=
  ((SmStrictSyntax.analyze body (SmStrictSyntax.block s)).map contains).getD false

def FunctionError (s : Text) :=
  DynamicFunction.Prepared SmStrictSyntax.identity SmStrictSyntax.identity ()
      [s] (.ok ⟨[],s⟩,()) ∧
  ∃ e, SmStrictSyntax.Decoded body (SmStrictSyntax.block s) e ∧ Contains e

theorem function_iff {s} : invalidFunction s = true ↔ FunctionError s := by
  constructor
  · intro hit
    unfold invalidFunction at hit
    cases read : SmStrictSyntax.analyze body (SmStrictSyntax.block s) with
    | none => rw [read] at hit; cases hit
    | some e =>
      rw [read] at hit
      exact ⟨SmStrictSyntax.prepared s,e,SmStrictSyntax.decoded_iff.mp read,contains_iff.mp hit⟩
  · rintro ⟨_,e,decoded,found⟩
    unfold invalidFunction
    rw [SmStrictSyntax.decoded_iff.mpr decoded]
    exact contains_iff.mpr found

end JsProof.Test262.SmSuperSyntax
