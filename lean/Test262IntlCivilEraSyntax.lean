import ObjectIntlCivilEraRun
import Test262IntlDateFractionSyntax
import Test262IntlLocaleCut

/-!
Only accept known calendars and the finite dates with proved
setFullYear/setHours semantics. A separator is mandatory between
adjacent years. Every template is checked including the inner join.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCivilEra
open Values (Text Number)
open Objects


open Intl.Options (ascii)
open IntlDateFraction (take Reader arrow)
open JsProof.Test262.Runtime (Lexeme)
open Temporal.Civil (System)
open Intl.CivilEra (Group Year)

abbrev Program := Intl.CivilEra.Program
abbrev Tokens := Runtime.Tokens

def key (ethiopic : Bool) := if ethiopic then "ethiopic" else "${calendar}"
def era (b) := "`Format of " ++ key b ++ " ISO ${isoYear} should have era part`"
def normal (b) := "`Era format of " ++ key b ++ " ISO ${isoYear} should be a string`"
def lengthy (b) := "`Era format of " ++ key b ++ " ISO ${isoYear} should not be empty`"
def year (b) := "`Format of " ++ key b ++ " ISO ${isoYear} should have year part`"
def includes := "`${format} should include ${eraPart.value} era`"
def same := "`${calendar} era does not change between negative to positive years`"
def distinct := "`${calendar} eras (${eras.join(\",\")}) should be unique`"
def absent := "`Format of ${calendar} should not have era part`"

def message (t : List Char) (e : Bool) :=
  IntlDateFraction.extra (era e) t <|> IntlDateFraction.extra (normal e) t <|>
  IntlDateFraction.extra (lengthy e) t <|> IntlDateFraction.extra (year e) t

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '>' then some (.symbol (.word ">"),cs)
  else if c = '`' then
    let t := c::cs
    message t false <|> message t true <|> IntlDateFraction.extra includes t <|>
    IntlDateFraction.extra distinct t <|> IntlDateFraction.extra same t <|>
    IntlDateFraction.extra absent t
  else Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

def kinds : List System := [.fixed .gregory,.fixed .civil,.fixed .tbla,.umalqura,.fixed .japanese,
  .fixed .roc,.fixed .buddhist,.fixed .coptic,.fixed .ethioaa,.hebrew,.fixed .indian,.fixed .persian,
  .chinese,.dangi]

def lookup (tag : Text) : List System → Option System
  | [] => none
  | x::xs => if tag = ascii x.name then some x else lookup tag xs

def calendar : Reader System
  | ⟨.str tag,_⟩::ts => do return (← lookup tag kinds,ts)
  | _ => none

def amount : Reader Year
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => do return (← Year.read (-(Int.ofNat n)),t)
  | ⟨.number n,_⟩::t => do return (← Year.read (.ofNat n),t)
  | _ => none

def dates : Nat → Reader (List Year)
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← amount ts
    match t with
    | ⟨.rb,_⟩::t => some ([v],t)
    | ⟨.comma,_⟩::t => do
      let (rest,t) ← dates n t
      return (v::rest,t)
    | _ => none

def groups : Nat → Reader (List Group)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← calendar (← take [.lb] ts)
    let (ys,t) ← dates 7 (← take [.comma,.lb] t)
    let (gs,t) ← groups n (← take [.rb,.comma] t)
    return (⟨c,ys⟩::gs,t)
end JsProof.Test262.IntlCivilEra
