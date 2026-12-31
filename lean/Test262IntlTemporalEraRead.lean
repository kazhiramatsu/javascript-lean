import Test262IntlTemporalEraInput
import Test262TemporalLex

/-!
Consume one header, the optional iterator helper and exactly the six
constructor calls in source order. Separate decimal Numbers from BigInt
and prohibit a line terminator after either return. Retain the polarity
and expected text of the assertions for the independent verdict.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalEra
open Values (Text Number)
open Objects


open Intl.TemporalEra
open Intl.Options (ascii)
open Temporal (World Family Payload)
open TemporalConstruct (Literal Input)


open TemporalLex (take)
abbrev Tokens := TemporalLex.Tokens
abbrev Words := List Runtime.Lexeme
def lexAll := TemporalLex.lexAll

inductive Observation where
  | begins (text : Text)
  | era (flag : Bool)
  | legacySame
  | legacyPrefix
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  form : Form
  assertions : List Observation
  deriving Repr, DecidableEq, Lean.ToExpr

def opt (utc : Bool) : Words :=
  [.lb,.str (ascii "en"),.rb,.comma,.lc,.word "era",.colon,.str (ascii "narrow")] ++
    (if utc then [.comma,.word "timeZone",.colon,.str (ascii "UTC")] else []) ++ [.rc]

def header (m : Form) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "formatter",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp] ts
  let t ← take [.rp,.semi] (← take (opt m.utc) t)
  if !m.parts then return t
  let t ← take [.word "function",.word "checkEra",.lp,.word "parts",.rp,.lc,
    .word "for",.lp,.word "let",.word "part",.word "of",.word "parts",.rp,.lc,
    .word "if",.lp,.word "part",.dot,.word "type",.same,.str (ascii "era"),
    .both,.word "part",.dot,.word "value",.dot,.word "startsWith",.lp,
    .str (ascii "A"),.rp,.rp,.word "return"] t
  let ⟨.js (.word "true"),false⟩::t := t | none
  let ⟨.js (.word "false"),false⟩::t ← take [.semi,.rc,.word "return"] t | none
  take [.semi,.rc] t

def literal : Literal → Tokens → Option Tokens
  | .integer (.ofNat n),ts => take [.number n] ts
  | .text x,ts => take [.str x] ts
  | .big (.ofNat n),⟨.big x,_⟩::ts => if x = n then some ts else none
  | _,_ => none

def consumeArgs : List Literal → Tokens → Option Tokens
  | [],ts => take [.rp] ts
  | x::xs,ts => do
    let t ← literal x ts
    consumeArgs xs (← if xs.isEmpty then some t else take [.comma] t)

def operand (m : Form) (k : Subject) (right : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Temporal",.dot,.word k.family.name,.lp] ts
  consumeArgs (args m k right) t

def call (m : Form) (k : Subject) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "formatter",.dot,.word m.method,.lp] ts
  let t ← operand m k false t
  if !m.range then return ← take [.rp] t
  take [.rp] (← operand m k true (← take [.comma] t))

def message (k : Subject) : Text :=
  ascii ((if k.family = .instant then "formatting an " else "formatting a ") ++
    k.family.name ++ " should work")

def sameMessage := ascii ("toLocaleString on an Instant with era option should return the " ++
  "same results as toLocaleString on the same Date with the same options")

def ending (k : Subject) := take [.comma,.str (message k),.rp,.semi]

def plain (m : Form) (s : Intl.DatePlain.Shape) (ts : Tokens) :
    Option (Observation × Tokens) := do
  let t ← call m (.plain s) (← take [.word "assert",.lp] ts)
  let (x,t) ← TemporalLex.string (← take [.dot,.word "startsWith",.lp] t)
  return (.begins x,← ending (.plain s) (← take [.rp] t))

def instant (m : Form) (ts : Tokens) : Option (Observation × Tokens) := do
  if !m.range then
    let t ← call m .instant (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
    let t ← take [.comma,.word "new",.word "Date",.lp,.number 0,.rp,.dot,
      .word "toLocaleString",.lp] t
    return (.legacySame,← take [.rp,.comma,.str sameMessage,.rp,.semi] (← take (opt false) t))
  let t ← take [.word "const",.word "dateResult",.eq,.word "formatter",.dot,
    .word "formatRange",.lp,.word "new",.word "Date",.lp,.number 0,.rp,.comma,
    .word "new",.word "Date",.lp,.number 1,.rp,.rp,.semi,.word "assert",.lp] ts
  let t ← call m .instant t
  let t ← take [.dot,.word "startsWith",.lp,.word "dateResult",.rp] t
  return (.legacyPrefix,← ending .instant t)

def checked (m : Form) (k : Subject) (ts : Tokens) : Option (Observation × Tokens) := do
  if !m.parts then
    return ← match k with
      | .plain s => plain m s ts
      | .instant => instant m ts
  let t ← take [.word "assert",.lp] ts
  let (flag,t) := match t with
    | ⟨.js .bang,_⟩::u => (false,u)
    | u => (true,u)
  let t ← call m k (← take [.word "checkEra",.lp] t)
  return (.era flag,← ending k (← take [.rp] t))

def statements (m : Form) : List Subject → Tokens → Option (List Observation)
  | [],[] => some []
  | [],_ => none
  | k::ks,ts => do
    let (x,t) ← checked m k ts
    return x :: (← statements m ks t)

def parseAs (m : Form) (ts : Tokens) : Option Program := do
  return ⟨m,← statements m kinds (← header m ts)⟩

def parse (ts : Tokens) : Option Program :=
  parseAs ⟨false,false⟩ ts <|> parseAs ⟨true,false⟩ ts <|>
  parseAs ⟨false,true⟩ ts <|> parseAs ⟨true,true⟩ ts

end JsProof.Test262.IntlTemporalEra
