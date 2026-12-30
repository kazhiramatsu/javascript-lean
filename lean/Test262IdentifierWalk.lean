import Test262IdentifierWalkRun
import Test262GlobalTop

/-!
Parse the enclosing Script and both function bodies, including tokens in the unreachable tail. A line terminator between return or throw and its argument fails closed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierWalk
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V initial)
open Compound.Env (Record)

abbrev lex := WhiteLex.lex

def expectation : Tokens → Option (Expected × Tokens)
  | ⟨.number n,_,_⟩::ts => some (.integer n,ts)
  | ⟨.str s,_,_⟩::ts => some (.str s,ts)
  | ⟨.word "undefined",_,_⟩::ts => some (.undef,ts)
  | _ => none

def withEntry := take [.word "with",.lp,.word "myObj",.rp,.lc]

def readReturn (wrapped : Bool) (ts : Tokens) : Option Tokens := do
  let t ← if wrapped then withEntry ts else pure ts
  let t ← Directive.continuation (← take [.word "return"] t)
  let t ← take [.word "x",.semi] t
  if wrapped then take [.rc] t else pure t

def nested (wrapped : Bool) (ts : Tokens) : Option (Body × Tokens) := do
  let (early,t) := match Directive.variableStatement "x" ts with
    | some (val,rest) => (some val,rest)
    | none => (none,ts)
  let t ← readReturn wrapped (← Directive.declaration "f2" t)
  let t ← take [.rc,.semi] t
  let (late,t) := match Directive.variableStatement "x" t with
    | some (val,rest) => (some val,rest)
    | none => (none,t)
  let t ← Directive.continuation (← take [.word "return"] t)
  let t ← take [.word "f2",.lp,.rp,.semi] t
  let (dead,t) := match Directive.variableStatement "x" t with
    | some (val,rest) => (some val,rest)
    | none => (none,t)
  match early,late,dead with
  | none,none,none => pure (.absent,t)
  | some v,none,none => pure (.before v,t)
  | none,some v,none => pure (.after v,t)
  | none,none,some v => pure (.dead v,t)
  | _,_,_ => none

def objectLiteral (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "var",.word "myObj",.eq,.lc,.word "x",.colon] ts
  let (s,t) ← string t
  return (s, ← take [.rc,.semi] t)

def closure (g : Nat) (ts : Tokens) : Option Program := do
  let (box,t) := match objectLiteral ts with
    | some (v,t) => (some v,t)
    | none => (none,ts)
  let t ← Directive.declaration "f1" t
  let (b,t) ← nested box.isSome t <|>
    (if box.isSome then (readReturn true t).map (Body.direct,·) else none)
  let t ← take [.rc,.word "if",.lp,.bang,.lp,.word "f1",.lp,.rp,.same] t
  let (expected,t) ← expectation t
  let t ← GlobalTop.errorBranch (← take [.rp,.rp,.lc] t)
  let [] ← take [.rc] t | none
  return .call g box b expected

def symbol (g : Nat) (ts : Tokens) : Option Program := do
  let t ← take [.word "this",.lb,.word "Symbol",.dot,.word "unscopables",.rb,.eq,
    .lc,.word "x",.colon,.word "true",.rc,.semi] ts
  let (e,[]) ← Directive.checkedNumber "x" t | none
  return .mark g e

def parse (ts : Tokens) : Option Program := do
  let (g,t) ← Directive.variableStatement "x" ts
  closure g t <|> symbol g t

def Pass (mode : Option Bool) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed mode strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) (selected : required mode strict) :
    Pass mode strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated selected ok⟩

theorem Pass.replay (ok : Pass mode strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧
    approved mode p = true ∧ required mode strict := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,run.1,run.2.1⟩

end JsProof.Test262.IdentifierWalk
