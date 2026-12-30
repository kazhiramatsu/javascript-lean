import Test262LineEvalRun

/-!
The four checks and all resets are mandatory and inspect the expression selected in their own clause. Throw has a restricted no-line-terminator production. An always-dead branch still needs a complete parse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LineEval
open JsProof.Values (Text Number)
open JsProof.Objects
open JsProof.Test262.Runtime (Input Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number)
open TopLevel (Env varProperty)
open JsProof.Objects.Assign (bind_some_iff)

def guardMessage (k : String) (ts : Tokens) : Option Tokens := do
  let t ← Directive.continuation (← take [.word "throw"] ts)
  let (_,t) ← string (← take [.word "new",.word "Test262Error",.lp] t)
  let t ← take [.plus,.lp,.word k,.rp] t <|> some t
  take [.rp,.semi,.rc] t

def assertion (k : String) (ts : Tokens) : Option (Objects.Value × Tokens) := do
  let t ← take [.word "if",.lp,.word k,WhiteLex.different] ts
  let (v,t) ← match t with
    | ⟨.number n,_,_⟩::rest => some (number n,rest)
    | ⟨.word "true",_,_⟩::rest => some (.primitive (.flag true),rest)
    | ⟨.word "false",_,_⟩::rest => some (.primitive (.flag false),rest)
    | _ => none
  return (v,← guardMessage k (← take [.rp,.lc] t))

def zero (k : String) (ts : Tokens) : Option Tokens := do
  let (0,t) ← Directive.assignment k ts | none
  return t

def outerClause (ts : Tokens) : Option (Outer × Tokens) := do
  let (y,t) ← Directive.variableStatement "y" ts
  let (z,t) ← Directive.variableStatement "z" t
  let (op,t) ← computation t
  let (expected,t) ← assertion "x" t
  return (⟨y,z,op,expected⟩,← zero "x" t)

def innerClause (ts : Tokens) : Option (Inner × Tokens) := do
  let (y,t) ← Directive.variableStatement "y" ts
  let (z,t) ← Directive.variableStatement "z" t
  let (s,t) ← string (← take [.word "eval",.lp] t)
  let (expected,t) ← assertion "result" (← take [.rp,.semi] t)
  return (⟨y,z,s,expected⟩,t)

def clauses (ts : Tokens) : Option Program := do
  let (a,t) ← outerClause ts
  let (b,t) ← outerClause t
  let (c,t) ← innerClause (← take [.word "var",.word "result",.semi] t)
  let (d,[]) ← innerClause (← zero "result" t) | none
  return .script a b c d

def isolated (ts : Tokens) : Option Program := do
  let (s,t) ← string (← take [.word "assert",.dot,.word "sameValue",.lp,.word "eval",.lp] ts)
  let ⟨.number n,_,_⟩::t ← take [.rp,.comma] t | none
  let [] ← take [.rp,.semi] t | none
  return .line s n

def parse (ts : Tokens) : Option Program := isolated ts <|> clauses ts


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.LineEval
