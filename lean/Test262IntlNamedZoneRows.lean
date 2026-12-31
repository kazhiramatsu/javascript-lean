import ObjectIntlNamedZoneCounter
import Test262IntlDateFractionSyntax
import Test262IntlLocaleCut

/-!
Every array cell is a string literal or an exact pair of string
literals. The second component remains a diagnostic-only binding.
Retain strict equality operands and dense iteration order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNamedZone
open Values (Text Number)
open Objects


open Intl.NamedZone
open Intl.Options (ascii)
open Intl.Catalogue (Zone Zones)

open IntlDateFraction (take)
abbrev Tokens := Runtime.Tokens
def next := Runtime.Lex.read false
def lexAll := IntlLocaleCut.lexAll next

structure Entry where
  key : Text
  detail : Option Text
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  form : Form
  rows : List Entry
  deriving Repr, Lean.ToExpr

def Program.keys (p : Program) := p.rows.map Entry.key

def label : Form → String
  | .bad => "invalidTimeZoneNames"
  | .utc => "validTimeZoneNames"
  | .legacy => "invalidTimeZones"
  | .etc => "utcIdentifiers"
  | .links => "timeZones"

def start : Tokens → Option (Form × Tokens)
  | ⟨.word "var",_⟩::⟨.word "invalidTimeZoneNames",_⟩::t => some (.bad,t)
  | ⟨.word "var",_⟩::⟨.word "validTimeZoneNames",_⟩::t => some (.utc,t)
  | ⟨.word "const",_⟩::⟨.word "invalidTimeZones",_⟩::t => some (.legacy,t)
  | ⟨.word "const",_⟩::⟨.word "timeZones",_⟩::t => some (.links,t)
  | ⟨.word "const",_⟩::⟨.word "utcIdentifiers",_⟩::t => some (.etc,t)
  | _ => none

def one (f : Form) (t : Tokens) : Option (Entry × Tokens) := do
  if f = .links then
    let ⟨.lb,_⟩::⟨.str s,_⟩::⟨.comma,_⟩::⟨.str k,_⟩::⟨.rb,_⟩::rest := t | none
    return (⟨s,some k⟩,rest)
  let ⟨.str s,_⟩::rest := t | none
  return (⟨s,none⟩,rest)

def readKeys (f : Form) : Nat → Tokens → Option (List Entry × Tokens)
  | _,⟨.rb,_⟩::⟨.semi,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← one f t
    match t with
    | ⟨.rb,_⟩::⟨.semi,_⟩::tail => return ([x],tail)
    | ⟨.comma,_⟩::tail =>
      let (xs,t) ← readKeys f n tail
      return (x::xs,t)
    | _ => none

def rows (ts : Tokens) : Option (Program × Tokens) := do
  let (f,t) ← start ts
  let (xs,t) ← readKeys f f.count (← take [.eq,.lb] t)
  return (⟨f,xs⟩,t)
end JsProof.Test262.IntlNamedZone
