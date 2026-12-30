import Test262IntlDateCalendarRead

/-!
Require complete ISO DateTime strings with a numeric offset, no calendar annotation and a syntactically valid non-critical zone. Instant and PlainDateTime read the same syntax with different offset semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateCalendar
open Values Objects


open Temporal (Family)
open Temporal.ISO (Reading convert Parsed parsed)
open Intl.Options (ascii)

def shape (s : Text) : Bool :=
  match s with
  | a::b::c::d::45::e::f::45::g::h::84::i::j::58::k::l::58::m::n::
      sign::o::p::58::q::r::tail =>
    [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r].all Temporal.ISO.decimal &&
      (decide (sign = 43) || decide (sign = 45)) &&
      (decide (tail = ascii "[UTC]") || decide (tail = ascii "[America/New_York]"))
  | _ => false

def inputs (p : Program) (a b : Family) :=
  (convert a p.first).isSome && (convert b p.second).isSome

def verify (p : Program) :=
  shape p.first && shape p.second && if p.mismatch then inputs p .instant .dateTime
    else inputs p .dateTime .dateTime && inputs p .date .date

def Matched (p : Program) (a b : Family) :=
  ∃ l r, Parsed a p.first l ∧ Parsed b p.second r

theorem present {x : Option Reading} (ok : x.isSome = true) : ∃ r, x = some r := by
  cases x with
  | some r => exact ⟨r,rfl⟩
  | none => cases ok

theorem matched {p a b} (ok : inputs p a b = true) : Matched p a b := by
  rw [inputs,Bool.and_eq_true] at ok
  obtain ⟨l,first⟩ := present ok.1
  obtain ⟨r,second⟩ := present ok.2
  exact ⟨l,r,parsed first,parsed second⟩

end JsProof.Test262.IntlDateCalendar
