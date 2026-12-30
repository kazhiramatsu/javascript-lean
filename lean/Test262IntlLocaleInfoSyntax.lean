import ObjectIntlInfoRecords
import Test262PromiseMethodLex

/-!
Closed observations on Intl.Locale info operations. Retain
the callee, every tag, filtering constants and expected lengths.
The spread token must be contiguous.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleInfo
open Values Objects


open Intl.Info (Tag)
open Intl.Options (ascii)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens

inductive Loop where
  | array | sorted | permitted
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | calendars (tag : Tag)
  | cycles (tag : Tag)
  | cycleList (tag : Tag) (choices : List Text)
  | zones (tag : Tag)
  | noZones (tag : Tag)
  | sortedZones (tag : Tag)
  | text (tag : Tag)
  | week (tag : Tag)
  | numbering (tag : Tag) (length : Nat)
  | collations (kind : Loop) (tags : List Tag)
  deriving Repr, Lean.ToExpr

inductive Profile where
  | shape | nonempty | compare
  deriving DecidableEq, Repr, Lean.ToExpr

namespace Read
def token (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '<',_ => some (.symbol (.word "<"),cs)
  | '>',_ => some (.symbol (.word ">"),cs)
  | '.','.'::'.'::tail => some (.symbol (.word "..."),tail)
  | _,_ => PromiseMethod.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (part,rest) ← token line c cs
    return part.emit line (← scan n part.after rest)

def tag (s : Text) : Option Tag :=
  ([.ar,.de,.en,.ja,.ko,.sv,.tr,.zh,.us] : List Tag).find? fun t => decide (t.raw = s)

def base (t : Lexeme) (method : String) : List Lexeme :=
  [.word "new",.word "Intl",.dot,.word "Locale",.lp,t,.rp,.dot,.word method,.lp,.rp]

def call (m : String) (ts : Tokens) : Option (Tag × Tokens) := do
  let ⟨.str s,_⟩::t ← PromiseMethod.take [.word "new",.word "Intl",.dot,.word "Locale",.lp] ts | none
  return (← tag s,← PromiseMethod.take [.rp,.dot,.word m,.lp,.rp] t)

def choices : Nat → PromiseMethod.Reader (List Text)
  | n+1,⟨.str s,_⟩::t => do
    if let ⟨.rb,_⟩::tail := t then return ([s],tail)
    let (xs,tail) ← choices n (← PromiseMethod.take [.comma] t)
    return (s::xs,tail)
  | _,_ => none

def positive (t : Tokens) : Option Tokens := do
  let ⟨.str _,_⟩::t ← PromiseMethod.take [.dot,.word "length",.word ">",.number 0,.comma] t | none
  PromiseMethod.take [.rp,.semi] t
end Read

def lexAll (body : String) : Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length+1) false cs with
  | none => reject "syntax" "unsupported Intl.Locale info token"
  | some ts => .ok ts
end JsProof.Test262.IntlLocaleInfo
