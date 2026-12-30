import Test262ShadowGlobalsResult
import Test262ShadowEffectsRead

/-!
The catalogue is fixed to §19. The template is inspected as a cooked
prefix, a single name expression and an exact suffix. Both deletion
programs are decoded independently and exhausted. No script content,
including arrow and return line boundaries, is elided.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGlobals
open JsProof.Values
open GlobalVisibility (ascii take)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalPrimitive (string boolean message start)
open ShadowEval (quoted)
open ShadowEffects (checkedReturn lineArrow)

abbrev lex := ShadowEval.lex

def available (ts : Tokens) : Option Scenario := do
  let t ← take [.word "let",.word "properties",.eq,.lb] ts
  let t ← take (catalogue.flatMap fun k => [.str k,.comma]) t
  let t ← lineArrow (← take [.rb,.semi,.word "properties",.eq,.word "properties",.dot,
    .word "filter",.lp,.word "name"] t)
  let t ← checkedReturn (.word "name") (← take [.lc] t)
  let t ← lineArrow (← take [.word "in",.word "globalThis",.semi,.rc,.rp,.semi,.word "const",
    .word "available",.eq,.word "properties",.dot,.word "filter",.lp,.word "name"] t)
  let t ← checkedReturn (.word "r") (← take [.lc] t)
  let ((a,.hole),t) ← TemplateValues.Read.segment true
    (← take [.dot,.word "evaluate",.lp] t) | none
  let ((b,.final),t) ← TemplateValues.Read.segment false (← take [.word "name"] t) | none
  guard (a.cooked = some headText ∧ b.cooked = some endText)
  let [] ← take [.rp,.semi,.rc,.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,
    .word "properties",.comma,.word "available",.rp,.semi] t | none
  return .available

/-- The token marker contains a colon and cannot be a raw identifier.
The shared scanner still rejects !== split across lexical tokens. -/
def different := Lexeme.word "operator:!=="

def part (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '!', '='::'='::rest => some (.symbol different,rest)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (piece,rest) ← part line c cs
    return piece.emit line (← scan n piece.after rest)

def bodyAfter (name : String) (ts : Tokens) : Option (Tokens × Tokens) := do
  let (body,t) ← quoted (← take [.word "const",.word name,.eq,.word "r",.dot,
    .word "evaluate",.lp] ts)
  guard (body.all fun n => n < 128)
  return (← scan (body.length+1) false (body.map Char.ofNat),← take [.rp,.semi] t)

def excluded : List Lexeme :=
  [.word "const",.word "esNonConfigValues",.eq,.lb,.str (ascii "undefined"),.comma,
    .str (ascii "Infinity"),.comma,.str (ascii "NaN"),.rb,.semi]

def descriptors : List Lexeme :=
  [.word "Object",.dot,.word "getOwnPropertyDescriptors",.lp,.word "globalThis",.rp]

def joined (name : String) :=
  [Lexeme.dot,.word "join",.lp,.str (ascii ", "),.rp,.semi,.word name,.semi]

def firstPass (ts : Tokens) : Option Unit := do
  let t ← lineArrow (← take (excluded ++ [.word "const",.word "entries",.eq,.word "Object",
    .dot,.word "entries",.lp] ++ descriptors ++ [.rp,.semi,.word "const",.word "missed",
    .eq,.word "entries",.dot,.word "filter",.lp,.word "entry"]) ts)
  let t ← lineArrow (← take [.word "entry",.lb,.number 1,.rb,.dot,.word "configurable",
    .same,.word "false",.rp,.dot,.word "map",.lp,.lp,.lb,.word "name",.rb,.rp] t)
  let t ← lineArrow (← take [.word "name",.rp,.dot,.word "filter",.lp,.word "name"] t)
  let [] ← take ([.bang,.word "esNonConfigValues",.dot,.word "includes",.lp,.word "name",
    .rp,.rp] ++ joined "missed") t | none
  return ()

def deletePass (ts : Tokens) : Option Unit := do
  let t ← lineArrow (← take ([.word "const",.word "ObjectKeys",.eq,.word "Object",.dot,
    .word "keys",.semi,.word "const",.word "hasOwn",.eq,.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.semi,.word "const",.word "savedGlobal",.eq,.word "globalThis",
    .semi,.word "const",.word "names",.eq,.word "Object",.dot,.word "keys",.lp] ++ descriptors ++
    [.rp,.semi] ++ excluded ++ [.word "const",.word "remainingNames",.eq,.word "names",
    .dot,.word "filter",.lp,.word "name"]) ts)
  let t ← checkedReturn (.word "false") (← take [.lc,.word "if",.lp,.word "esNonConfigValues",
    .dot,.word "includes",.lp,.word "name",.rp,.rp,.lc] t)
  let g := Lexeme.str (ascii "globalThis")
  let t ← checkedReturn (.word "hasOwn") (← take [.semi,.rc,.word "if",.lp,.word "name",
    different,g,.rp,.lc,.word "delete",.word "globalThis",.lb,.word "name",.rb,.semi] t)
  let [] ← take ([.dot,.word "call",.lp,.word "globalThis",.comma,.word "name",.rp,.semi,
    .rc,.rc,.rp,.semi,.word "delete",.word "globalThis",.lb,g,.rb,.semi,.word "if",.lp,
    .word "hasOwn",.dot,.word "call",.lp,.word "savedGlobal",.comma,g,.rp,.rp,.lc,
    .word "remainingNames",.dot,.word "push",.lp,g,.rp,.semi,.rc,.word "const",.word "failedDelete",
    .eq,.word "remainingNames"] ++ joined "failedDelete") t | none
  return ()

def config (ts : Tokens) : Option Scenario := do
  let (body,t) ← bodyAfter "anyMissed" ts
  firstPass body
  let (first,t) ← string (← start [.word "anyMissed"] t)
  let (body,t) ← bodyAfter "result" (← message t)
  deletePass body
  let (last,t) ← string (← start [.word "result"] t)
  let [] ← message t | none
  return .config first last

def status (inner : List Lexeme) (ts : Tokens) : Option (Bool × Tokens) := do
  let (body,t) ← ShadowWrap.evaluation
    (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let [] ← take inner body | none
  let (b,t) ← boolean (← take [.comma] t)
  return (b,← message t)

def ordinary (ts : Tokens) : Option Scenario := do
  let (a,t) ← status [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "globalThis",
    .rp,.same,.word "Object",.dot,.word "prototype"] ts
  let (b,t) ← status [.word "Object",.dot,.word "isExtensible",.lp,.word "globalThis",.rp] t
  let (c,t) ← status [.word "globalThis",.dot,.word "constructor",.same,.word "Object"] t
  let (d,t) ← status [.word "let",.word "result",.semi,.word "try",.lc,.word "globalThis",
    .dot,.word "__proto__",.eq,.lc,.word "x",.colon,.number 2,.rc,.semi,.word "result",.eq,
    .word "true",.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "result",.eq,
    .word "false",.semi,.rc,.word "result",.semi] t
  let (e,[]) ← status [.word "Reflect",.dot,.word "set",.lp,.word "globalThis",.comma,
    .str (ascii "__proto__"),.comma,.lc,.word "x",.colon,.number 1,.rc,.rp,.both,
    .word "Reflect",.dot,.word "setPrototypeOf",.lp,.word "globalThis",.dot,.word "__proto__",
    .comma,.lc,.word "x",.colon,.number 2,.rc,.rp,.semi] t | none
  return .ordinary [a,b,c,d,e]

def parse (ts : Tokens) : Option Program := do
  let (kind,t) ← ShadowGate.init .evaluate ts
  let t ← take ShadowGate.setupRealm t
  let script ← available t <|> config t <|> ordinary t
  return ⟨kind,script⟩

end JsProof.Test262.ShadowGlobals
