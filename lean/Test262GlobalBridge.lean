import Test262GlobalBridgeCases
import Test262GlobalLayerNested

/-!
Tie each expected error to the complete declaration list from the decoded Script. A fresh lexical name, a fresh variable or function, and a global property have different acceptance tests. No arbitrary nested expression, trailing statement, or abandoned probe is permitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalBridge
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (room reserve pending installed)
open EvalPreflight (Kind Name Definable canVar canFunction)
open GlobalLayer (piece literal caught closed same prevent complete)

abbrev lex := WhiteLex.lex

def declaration (name : String) : Form → List Lexeme
  | .lexical => [.word "let",.word name,.semi]
  | .variable => [.word "var",.word name,.semi]
  | .function => [.word "function",.word name,.lp,.rp,.lc,.rc]

def Trial.payload (earlier : Bool) (t : Trial) :=
  (if earlier then declaration "x" .variable else
    [.word "executed",.eq,.word "true",.semi]) ++ declaration t.name t.form

def Trial.expect (earlier : Bool) (t : Trial) (ts : Tokens) : Option Tokens := do
  let err := match t.expected with
    | .typeError => "TypeError"
    | .syntaxError => "SyntaxError"
  let p ← closed (← piece true (t.payload earlier) (← caught err ts))
  if earlier then
    closed (← take [.word "x",.semi] (← caught "ReferenceError" p))
  else same [.word "executed",.comma,.word "false"] p

def trials (earlier : Bool) : List Trial → Tokens → Option Unit
  | [],ts => complete ts
  | t::rest,ts => do trials earlier rest (← t.expect earlier ts)

def tail (p : Program) (ts : Tokens) : Option Program := do
  trials p.earlier p.trials ts
  return p

def decls : List Lexeme :=
  declaration "test262Let" .lexical ++
  [.word "const",.word "test262Const",.eq,.word "null",.semi,
    .word "class",.word "test262Class",.lc,.rc]

def names (ts : Tokens) : Option Program := do
  if let some t := take decls ts then return ← tail .names t
  let t ← take (declaration "test262Var" .variable) ts
  if let some more := take (declaration "test262Fn" .function) t then
    return ← tail .globalVars more
  let t ← take decls t
  let t ← piece true (declaration "test262Var" .variable) t
  let t ← piece true (declaration "test262Var" .function) t
  tail .variables t

def denial (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "executed",.eq,.word "false",.semi] ts
  let t ← prevent t
  tail (.deny false) t <|> tail (.deny true) t

def opening (name : String) :=
  take [.word "Object",.dot,.word "defineProperty",.lp,.word "this",.comma,
    literal name,.comma,.lc,.word "configurable",.colon]

def finish := take [.rc,.rp,.semi]

def simple (name : String) (cfg : Bool) (ts : Tokens) : Option Tokens := do
  finish (← take [.word (if cfg then "true" else "false")] (← opening name ts))

def property (ts : Tokens) : Option Program := do
  let t ← simple "test262Configurable" true ts
  let t ← simple "test262NonConfigurable" false t
  let t ← piece true (declaration "test262Configurable" .lexical) t
  tail .property t

def enumerable (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.comma,.word "enumerable",.colon] ts
  let (e,t) ← ((take [.word "true"] t).map (true,·)) <|>
      ((take [.word "false"] t).map (false,·))
  return (e,← finish t)

def dataProperty (name : String) (w : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← opening name ts
  enumerable (← take [.word "false",.comma,.word "value",.colon,.number 0,.comma,
    .word "writable",.colon,.word (if w then "true" else "false")] t)

def fnField (name : String) := take [.comma,.word name,.colon,.word "function",.lp,.rp,.lc,.rc]

def accessor (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "false"] (← opening name ts)
  enumerable (← fnField "set" (← fnField "get" t))

def descriptors (ts : Tokens) : Option Program := do
  let (e,t) ← dataProperty "data1" true ts
  let (true,t) ← dataProperty "data2" false t | none
  let (false,t) ← dataProperty "data3" false t | none
  let (a,t) ← accessor "accessor1" t
  let (b,t) ← accessor "accessor2" t
  tail (.descriptors e a b) t

def parse (ts : Tokens) : Option Program :=
  names ts <|> denial ts <|> property ts <|> descriptors ts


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
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,run.1⟩

end JsProof.Test262.GlobalBridge
