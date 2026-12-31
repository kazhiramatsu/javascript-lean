import ObjectIntlClockAliasCompare
import Test262IntlDateFractionSyntax
import Test262IntlLocaleCut

/-!
Read a strict ellipsis token for each spread. Preserve both input names,
both resolved name assertions and the numeric epoch arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlClockAlias
open Values (Text Number)
open Objects


open Intl.ClockAlias
open Intl.Options (ascii)
open Intl.NamedZone (Edition)

open IntlDateFraction (take)
abbrev Tokens := Runtime.Tokens

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '.','.'::'.'::tail => some (.symbol (.word "..."),tail)
  | '.','.'::_ => none
  | other,t => Runtime.Lex.read false line other t

def lexAll := IntlLocaleCut.lexAll next

structure Program where
  left : Text
  right : Text
  stamp : Nat
  stamp2 : Nat
  required : Text
  required2 : Text
  deriving Repr, Lean.ToExpr, DecidableEq

def base (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "baseOptions",.eq,.lc,.word "timeZoneName",.colon,.str (ascii "long"),
    .comma,.word "year",.colon,.str (ascii "numeric"),.comma,.word "month",.colon,
    .str (ascii "long"),.comma] t
  take [.word "day",.colon,.str (ascii "numeric"),.comma,.word "hour",.colon,.str (ascii "numeric"),
    .comma,.word "minute",.colon,.str (ascii "numeric"),.rc,.semi] t

def format (id : String) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "const",.word id,.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.str (ascii "en"),.comma,.lc,.word "...",.word "baseOptions",.comma,.word "timeZone",.colon] t
  let ⟨.str s,_⟩::t := t | none
  return (s,← take [.rc,.rp,.semi] t)

def zone (k : String) (t : Tokens) :=
  take [.word "const",.word ("resolvedId"++k),.eq,.word ("dtf"++k),.dot,
    .word "resolvedOptions",.lp,.rp,.dot,.word "timeZone",.semi] t

def call (k : String) (t : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::t ← take [.word "const",.word ("output"++k),.eq,.word ("dtf"++k),.dot,
    .word "format",.lp] t | none
  return (n,← take [.rp,.semi] t)

def requirement (id : String) (t : Tokens) : Option (Text × Tokens) := do
  let ⟨.str s,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,.word id,.comma] t | none
  return (s,← take [.rp,.semi] t)

def parse (t : Tokens) : Option Program := do
  let (a,t) ← format "dtf1" (← base t)
  let (b,t) ← format "dtf2" t
  let t ← zone "2" (← zone "1" t)
  let (m,t) ← call "1" t
  let (n,t) ← call "2" t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "output1",.comma,.word "output2",.rp,.semi] t
  let (x,t) ← requirement "resolvedId1" t
  let (y,[]) ← requirement "resolvedId2" t | none
  return ⟨a,b,m,n,x,y⟩
end JsProof.Test262.IntlClockAlias
