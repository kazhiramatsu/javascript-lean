import Test262IntlDateErrorsParts

/-!
Read the DateTimeFormat receiver, each expected error class and
all operands. Poison methods are installed before the first use of
their bindings. The loop has an explicit protected call for every
numeric cell and a discarded result assignment on normal completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateErrors
open Values Objects


open IntlRangeErrors (Term Failure)
open IntlRangeErrors.Read (errorBody term expected callback)
open PromiseMethod (Reader take message)
open GeneratorMeta (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Program where
  | parts (xs : List Trial)
  | bound (xs : List Number)
  deriving Repr, Lean.ToExpr

namespace Read
def argument (poison declared : Bool) : Reader Term
  | ⟨.str s,_⟩::t => some (.literal (.text s),t)
  | ⟨.word "obj1",_⟩::t => if poison then some (.poison false,t) else none
  | ⟨.word "obj2",_⟩::t => if poison then some (.poison true,t) else none
  | ⟨.word "s",_⟩::t => if declared then some (.sharedSymbol,t) else none
  | ts => term .parts false ts

def trial (poison declared : Bool) : Reader Trial := fun ts => do
  let ⟨.word err,_⟩::t ← take [.word "assert",.dot,.word "throws",.lp] ts | none
  let e ← expected err
  let t ← callback (← take [.comma] t)
  let (x,t) ← argument poison declared (← take [.word "dtf",.dot,.word "formatToParts",.lp] t)
  return (⟨x,e⟩,← message (← take [.rp,.semi,.rc] t))

def partTrials (poison : Bool) : Nat → Bool → Tokens → Option (List Trial)
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,declared,ts => do
    if let some t := take [.word "var",.word "s",.eq,.word "Symbol",.lp,.str [49],.rp,.semi] ts then
      guard (!declared)
      return ← partTrials poison n true t
    let (x,t) ← trial poison declared ts
    return x::(← partTrials poison n declared t)

def options (ts : Tokens) (name key : String) : Option Tokens := do
  errorBody (← take [.word "var",.word name,.eq,.lc,.word key,.colon,.word "function"] ts)

def parts (ts : Tokens) : Option Program := do
  let first := options ts "obj1" "valueOf"
  let t ← match first with
    | some t => options t "obj2" "toString"
    | none => some ts
  let t ← take [.word "var",.word "dtf",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.lb,.str (ascii "pt-BR"),.rb,.rp,.semi] t
  return .parts (← partTrials first.isSome t.length false t)

def elements : Nat → Reader (List Number)
  | 0,_ => none
  | n+1,ts => do
    let (.literal (.number v),t) ← term .parts false ts | none
    if let some tail := take [.rb,.semi] t then return ([v],tail)
    let (xs,tail) ← elements n (← take [.comma] t)
    return (v::xs,tail)

def bound (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "invalidValues",.eq,.lb] ts
  let (xs,t) ← elements t.length t
  let t ← take [.word "var",.word "format",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.rp,.semi] t
  let t ← take [.word "invalidValues",.dot,.word "forEach",.lp,.word "function",.lp,
    .word "value",.rp,.lc] t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc,.word "var",.word "result",.eq,
    .word "format",.dot,.word "format",.lp,.word "value",.rp,.semi,.rc,.comma] t
  let [] ← take [.str (ascii "Invalid value "),.plus,.word "value",.plus,
    .str (ascii " was not rejected."),.rp,.semi,.rc,.rp,.semi] t | none
  return .bound xs
end Read

def parse (ts : Tokens) := Read.parts ts <|> Read.bound ts
end JsProof.Test262.IntlDateErrors
