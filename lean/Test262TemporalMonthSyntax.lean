import Test262TemporalYear
import ObjectTemporalCivilMetricMonth

/-!
Two-row month checks. A length bound is kept separate from a numeric
bound because the comparison in the source is strictly less than.
An Object.entries binding carries a string key to Temporal.from.
The two other heads bind numeric values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open Values

structure Row where
  year : Nat
  cells : List Nat
  deriving Lean.ToExpr

inductive Source where
  | entries
  | computed
  | condition (split common long short : Nat)
  deriving Lean.ToExpr

structure Program where
  calendar : Series
  kind : CalendarYear.Kind
  a : Row
  b : Row
  source : Source
  limit : Option Nat
  deriving Lean.ToExpr

def Program.stop (p : Program) (r : Row) : Nat := p.limit.getD r.cells.length

def Program.expected (p : Program) (r : Row) (m : Nat) : Option Nat :=
  match p.source with
  | .entries | .computed => CalendarMonth.width r.cells (m-1)
  | .condition split common long short =>
    some (if m ≠ split then common else if r.year = p.a.year then long else short)

def Source.stringYear : Source → Bool
  | .entries => true
  | _ => false

abbrev Tokens := TemporalLex.Tokens

-- Only the complete template with one interpolation is supported.
def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let emit := fun (n : String) rest => do
      return ⟨.js (.word n),line⟩ :: (← scan fuel false rest)
    match c,cs with
    | '<',tail => emit "#less" tail
    | '!', '='::'='::tail => emit "#different" tail
    | '=', '='::tail => emit "#equal" tail
    | '`', '$'::'{'::'d'::'a'::'t'::'e'::'}'::'`'::tail => emit "#message" tail
    | _,_ =>
      let (p,t) ← Runtime.Lex.read false line c cs
      match p with
      | .space next => scan fuel next t
      | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported calendar month token"

namespace Parser
open TemporalLex (Reader take name family)
open TemporalYear.Parser (unsigned entries)

def array : Reader (List Nat) := fun ts => do
  entries 16 (← take [.lb] ts)

def row : Reader Row := fun ts => do
  let (y,t) ← unsigned ts
  let (xs,t) ← array (← take [.colon] t)
  return (⟨y,xs⟩,t)

def table (ts : Tokens) : Option (Row × Row × Tokens) := do
  let t ← take [.word "const",.word "sampleYears",.eq,.lc] ts
  let (a,t) ← row t
  let (b,t) ← row (← take [.comma] t)
  let t := (take [.comma] t).getD t
  let t ← take [.rc,.semi,.word "for",.lp,.word "var",.lb,.word "year",.comma,
    .word "daysInMonth",.rb,.word "of",.word "Object",.dot,.word "entries",.lp,
    .word "sampleYears",.rp,.rp,.lc] t
  return (a,b,t)

def pair (ts : Tokens) : Option (Nat × Nat × Tokens) := do
  let (a,t) ← unsigned (← take [.word "const",.word "leapYear",.eq] ts)
  let (b,t) ← unsigned (← take [.semi,.word "const",.word "commonYear",.eq] t)
  return (a,b,← take [.semi] t)

def computed (ts : Tokens) : Option (List Nat × List Nat × Tokens) := do
  let (xs,t) ← array (← take [.word "const",.word "leapYearDaysInMonth",.eq] ts)
  let (ys,t) ← array (← take [.semi,.word "const",.word "commonYearDaysInMonth",.eq] t)
  let t ← take [.semi,.word "const",.word "daysInMonth",.eq,.lc,.rc,.semi,
    .word "daysInMonth",.lb,.word "leapYear",.rb,.eq,.word "leapYearDaysInMonth",.semi,
    .word "daysInMonth",.lb,.word "commonYear",.rb,.eq,.word "commonYearDaysInMonth",.semi] t
  return (xs,ys,t)

def outer (letYear : Bool) (ts : Tokens) : Option Tokens :=
  take [.word "for",.lp,.word (if letYear then "let" else "var"),.word "year",.word "of",
    .lb,.word "leapYear",.comma,.word "commonYear",.rb,.rp,.lc] ts

end Parser

end JsProof.Test262.TemporalMonth
