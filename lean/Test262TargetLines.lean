import Test262TargetLinesSteps

/-!
Track both line terminators and refuse altered assertion operands. Neither boundary imposes a restricted line-terminator production on new . target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TargetLines
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open CallTarget (slot global read save call body null initial Store)

abbrev lex := TemplateValues.lex
structure Checks where
  called : Bool
  made : Bool
  deriving Repr, Lean.ToExpr
structure Program where
  spaces : Checks
  breaks : Checks
  flat : Checks
  multi : Checks
  deriving Repr, Lean.ToExpr

def value (id : ObjectId) (same : Bool) : V := if same then .object id else .undef

def Checks.good (c : Checks) := !c.called && c.made
def Checks.Correct (c : Checks) (f : ObjectId) :=
  value f c.called = .undef ∧ value f c.made = .object f

theorem Checks.correct (c : Checks) (id : ObjectId) (ok : c.good = true) : c.Correct id := by
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> cases ok
  exact ⟨rfl,rfl⟩

def approved (p : Program) := p.spaces.good && p.breaks.good && p.flat.good && p.multi.good

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧ Complete strict ∧ p.spaces.Correct 7 ∧ p.breaks.Correct 10 ∧
  p.flat.Correct 13 ∧ p.multi.Correct 16

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  obtain ⟨abc,d⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp abc
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨ok,complete strict,Checks.correct _ _ a,Checks.correct _ _ b,
    Checks.correct _ _ c,Checks.correct _ _ d⟩

def target : Tokens → Option (Bool × Bool × Tokens)
  | ⟨.word "new",_⟩::⟨.dot,l⟩::⟨.word "target",r⟩::⟨.semi,_⟩::ts => some (l,r,ts)
  | _ => none

theorem whitespace (a l r b : Bool) (ts : Tokens) :
    target (⟨.word "new",a⟩::⟨.dot,l⟩::⟨.word "target",r⟩::⟨.semi,b⟩::ts) = some (l,r,ts) := rfl

def assertion (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let ⟨.word e,_⟩::t ← CallTarget.checkBegin ts | none
  guard (e = name ∨ e = "undefined")
  return (decide (e = name),← CallTarget.checkEnd t)

def pair (name : String) (line : Bool) (ts : Tokens) : Option (Checks × Tokens) := do
  let t ← take [.word "var",.word name,.eq,.word "function",.lp,.rp,.lc,
    .word "newTarget",.eq] ts
  let (l,r,t) ← target t
  guard (l = line ∧ r = line)
  let (direct,t) ← assertion name (← take [.rc,.semi,.word name,.lp,.rp,.semi] t)
  let (built,t) ← assertion name (← take [.word "new",.word name,.lp,.rp,.semi] t)
  return (⟨direct,built⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← pair "withSpaces" false (← CallTarget.declaredTarget ts)
  let (b,t) ← pair "withLineBreaks" true (← CallTarget.reset t)
  let (c,t) ← pair "withSLDC" false t
  let (d,[]) ← pair "withMLC" true t | none
  return ⟨a,b,c,d⟩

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
    TemplateValues.Scanner.Scanned [] false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,TemplateValues.scanned scan,parsed,run.1⟩

end JsProof.Test262.TargetLines
