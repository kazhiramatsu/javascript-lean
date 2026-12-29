import ObjectTemporalCivilMetricSeries
import Test262TemporalLex

/-!
Counted loops over a dense array of integer literals. The expected
expression is evaluated from the array and two optional numeric arms.
Calendar observations never use these data as a lookup table.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalYear
open Objects.Temporal Objects.Temporal.CalendarYear
open Values

inductive Expression where
  | includes (table : List Nat)
  | branch (table : List Nat) (yes no : Nat)
  | literal (value : Nat)
  deriving Lean.ToExpr

structure Program where
  calendar : Series
  start : Nat
  stop : Nat
  kind : CalendarYear.Kind
  property : CalendarYear.Property
  expected : Expression
  deriving Lean.ToExpr

abbrev Tokens := TemporalLex.Tokens

-- The two punctuation tokens cannot be produced by the identifier lexer.
def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if c = '<' then
      return ⟨.js (.word "#less"),line⟩ :: (← scan fuel false cs)
    if c = '?' then
      return ⟨.js (.word "#question"),line⟩ :: (← scan fuel false cs)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported calendar loop token"

namespace Parser
open TemporalLex (Reader take name word family)

def unsigned : Reader Nat
  | ⟨.js (.number n),_⟩::ts => some (n,ts)
  | _ => none

def entries : Nat → Reader (List Nat)
  | _,⟨.js .rb,_⟩::ts => some ([],ts)
  | 0,_ => none
  | fuel+1,ts => do
    let (n,t) ← unsigned ts
    if let some t := take [.rb] t then return ([n],t)
    let (rest,t) ← entries fuel (← take [.comma] t)
    return (n::rest,t)

def endArray : Tokens → Option Tokens
  | ⟨.js .semi,_⟩::ts => some ts
  | t@((⟨.js (.word "for"),true⟩)::_) => some t
  | _ => none

def source (ts : Tokens) : Option (Series × Option (List Nat) × Tokens) := do
  let (id,t) ← name (← take [.word "const",.word "calendar",.eq] ts)
  let t ← take [.semi] t
  let (compact,t) ← (do
    if let some a := take [.word "const",.word "options",.eq,.lc,.word "overflow",.colon] t then
      let (policy,u) ← name a
      guard (policy = "reject")
      return (false,← take [.rc,.semi] u)
    return (true,t))
  let c ← Series.identify id compact
  if let some t := take [.word "const",.word "leapYears",.eq,.lb] t then
    let (xs,t) ← entries 128 t
    return (c,some xs,← endArray t)
  return (c,none,t)

def setup (ts : Tokens) : Option (Calendar × Option (List Nat) × Tokens) := do
  let (.fixed c,xs,t) ← source ts | none
  return (c,xs,t)

def loop (ts : Tokens) : Option (Nat × Nat × Tokens) := do
  let (start,t) ← unsigned (← take [.word "for",.lp,.word "var",.word "year",.eq] ts)
  let (stop,t) ← unsigned (← take [.semi,.word "year",.word "#less"] t)
  let ⟨.js .increment,false⟩::t ← take [.semi,.word "year"] t | none
  return (start,stop,← take [.rp,.lc] t)

end Parser
end JsProof.Test262.TemporalYear
