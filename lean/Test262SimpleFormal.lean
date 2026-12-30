import Test262SimpleFormalBind

/-!
Sloppy Scripts only. The recognized program must contain a real strict-mode restriction. A dormant expression completes with the fresh closure. The one active expression receives an object through the parameter named eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SimpleFormal
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)

inductive Program where
  | dormant (h : Head)
  | invoke (count : Nat)
  deriving Repr, Lean.ToExpr

def expression (ts : Tokens) : Option Program := do
  let (h,ts) ← head (← take [.lp] ts)
  let [] ← take [.lc,.rc,.rp,.semi] ts | none
  pure (.dormant h)

def invocation (ts : Tokens) : Option Program := do
  let ts ← take [.word "let",.word "exprCallCount",.eq,.number 0,.semi,
    .word "let",.word "evalValue",.eq,.lc,.rc,.semi,
    .word "let",.word "foo",.eq,.word "function",.lp,.word "eval",.rp,.lc] ts
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "eval",.comma,.word "evalValue",
    .rp,.semi,.word "exprCallCount",.addEq,.number 1,.semi,.rc,.semi,
    .word "foo",.lp,.word "evalValue",.rp,.semi] ts
  let (n,ts) ← numberToken (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "exprCallCount",.comma] ts)
  let [] ← take [.rp,.semi] ts | none
  pure (.invoke n)

def parse (ts : Tokens) := expression ts <|> invocation ts

def approved : Program → Bool
  | .dormant h => h.allowed false && !h.allowed true
  | .invoke n => evalHead.allowed false && !evalHead.allowed true && decide (n = 1)

def Restricted (h : Head) := h.Legal false ∧ ¬ h.Legal true

theorem policy {h : Head} :
    (h.allowed false && !h.allowed true) = true ↔ Restricted h := by
  rw [Bool.and_eq_true,Bool.not_eq_true',Head.allowed_iff,← Bool.not_eq_true,Head.allowed_iff]
  rfl

def Effects : Program → Prop
  | .dormant h =>
    Restricted h ∧ Created h "" initial global ∧
    (ordinary initial (h.display "") h.params.length).1 = 7
  | .invoke n => Restricted evalHead ∧ Called n

theorem approved_iff {p} : approved p = true ↔ Effects p := by
  cases p with
  | dormant h =>
    rw [approved,policy,Effects]
    exact ⟨fun ok => ⟨ok,created ..,rfl⟩,fun result => result.1⟩
  | invoke n =>
    rw [approved,Bool.and_eq_true,policy,decide_eq_true_eq,one_call,Effects]

def Pass (effective : String) :=
  ∃ ts p, LexedWith lex false effective ts ∧ parse ts = some p ∧ Effects p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) :
    Pass (script false raw) :=
  ⟨_,_,lexedWith lex bind comment tokens false,parsed,approved_iff.mp ok⟩

theorem Pass.replay {src} (ok : Pass src) :
    ∃ ts p, LexedWith lex false src ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,approved_iff.mpr e⟩

end JsProof.Test262.SimpleFormal
