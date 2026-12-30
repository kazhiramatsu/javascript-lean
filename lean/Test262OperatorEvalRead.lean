import Test262OperatorEvalLaws
import Test262NumeralLex
import Test262AsyncFromSyncSyntax

/-!
Direct eval is recognized only in the third operand. The diagnostic repeats that same operand. Decoded text is retained and checked by the inner evaluator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorEval
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open JsProof.Objects.Strings
open StringScripts (World getter proto)
open StringEvalVar (Argument Permission evaluate Input Created)
open StringCreation (realm)
open Assignments (ascii)
open PrimitiveHome (key)

open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken booleanToken start)

namespace Lex

def read (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '!', '='::'='::t => some (.symbol (.word "!=="),t)
  | _,_ => Runtime.Lex.read false line c cs

abbrev scan := Numeral.Scanner.Stream.scan read
abbrev Scanned := Numeral.Scanner.Stream.Scanned read
end Lex

def lex (s : String) : JsProof.Result Tokens :=
  match Lex.scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "operator-eval" "unsupported operator token"

theorem scanned (h : lex s = .ok ts) : Lex.Scanned false (bytes s) ts := by
  unfold lex at h
  split at h
  next seen => cases h; exact Numeral.Scanner.Stream.sound seen
  next => cases h

namespace Read

def argument : Tokens → Option (Argument × Tokens)
  | ⟨.word "undefined",_⟩::t => some (.binding,t)
  | ⟨.word "void",_⟩::⟨.number 0,_⟩::t => some (.discard,t)
  | ⟨.word "eval",_⟩::⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::t => some (.script s,t)
  | _ => none

def expr (m : Method) (ts : Tokens) : Option (Argument × Tokens) := do
  match m with
  | .append =>
    let (a,t) ← argument ts
    pure (a,← take [.plus,.str []] t)
  | _ =>
    let op := match m with | .logical => Lexeme.bang | _ => Lexeme.plus
    let (a,t) ← argument (← take [op,.lp] ts)
    pure (a,← take [.rp] t)

def operation : Tokens → Option (Method × Argument × Tokens)
  | ⟨.word "isNaN",_⟩::⟨.lp,_⟩::t => do
    let (a,t) ← expr .plus t
    pure (.plus,a,← take [.rp] t)
  | ⟨.bang,l⟩::t => do
    let (a,t) ← expr .logical (⟨.bang,l⟩::t)
    pure (.logical,a,t)
  | t => do
    let (a,t) ← expr .append t
    pure (.append,a,t)

def expected (m : Method) (ts : Tokens) : Option (V × Tokens) := do
  match m with
  | .append =>
    let (s,t) ← textToken ts
    pure (.primitive (.text s),t)
  | _ =>
    let (b,t) ← booleanToken ts
    pure (.primitive (.flag b),t)

def same : Argument → Argument → Bool
  | .binding,.binding | .discard,.discard => true
  | .script a,.script b => decide (a = b)
  | _,_ => false

/-- The second logical check can report global undefined while testing
void 0. No diagnostic may introduce different dynamic source text. -/
def diagnostic : Method → Argument → Argument → Bool
  | .logical,.discard,.binding => true
  | _,a,b => same a b

theorem diagnostic_equivalent {m a b} (ok : diagnostic m a b = true)
    (allow : Permission) (strict : Bool) :
    evaluate allow strict a initial = evaluate allow strict b initial := by
  cases m <;> cases a <;> cases b <;> first
    | rfl
    | cases ok
    | have eq := of_decide_eq_true ok
      cases eq
      rfl

def row (ts : Tokens) : Option (Argument × Check × Tokens) := do
  let (m,a,t) ← operation (← take [.word "if",.lp] ts)
  let (v,t) ← expected m (← take [.word "!=="] t)
  let t ← start "throw" (← take [.rp,.lc] t)
  let (_,t) ← textToken (← take [.word "new",.word "Test262Error",.lp] t)
  let (b,t) ← expr m (← take [.plus,.lp] t)
  guard (diagnostic m a b)
  pure (a,⟨m,v⟩,← take [.rp,.rp,.semi,.rc] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (.binding,x,t) ← Read.row ts | none
  let (.discard,y,t) ← Read.row t | none
  let (.script code,z,[]) ← Read.row t | none
  pure ⟨x,y,code,z⟩

end JsProof.Test262.OperatorEval
