import Test262TemporalStyleCheckRead

/-!
The numeric constructor fields and their calendar slot are represented separately. The partial date cases supply a Gregorian calendar and an explicit ISO reference day or year. Both styles together use the same conflict rule as the loop.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStyleCheck
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm text)
open TemporalTypes (Available TypeErrorInfo)
open TemporalIntlCalendar (ErrorReady)
open TemporalLocaleFormat (Bag KeyPart LocaleArg Call Live Prepare componentValue)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalStringPrecision (Saved Bound bound)
open TemporalLex (Reader take word string)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Part Style)

def double (ts : Tokens) : Option Program := do
  let (input,t) ← TemporalConstruct.construct (← take [.word "const",.word "item",.eq] ts)
  let t ← take ([Runtime.Lexeme.semi] ++ beginThrow ++
    [.word "item",.dot,.word "toLocaleString",.lp]) t
  let (tag,t) ← string t
  let [] ← take [.comma,.lc,.word "dateStyle",.colon,.str (ascii "full"),.comma,
    .word "timeStyle",.colon,.str (ascii "full"),.rc,.rp,.semi,.rc,.rp,.semi] t | none
  if input.family = .monthDay ∨ input.family = .yearMonth then
    guard (tag = ascii "en-u-ca-gregory")
    let [x,y,.text cal,a] := input.args | none
    guard (cal = ascii "gregory")
    return ⟨"item",⟨input.family,[x,y,.missing,a]⟩,.gregory,.single .enGregory⟩
  guard (tag = ascii "en" ∧ input.family ≠ .duration)
  return ⟨"item",input,.iso,.single .en⟩

def parse (ts : Tokens) : Option Program :=
  match take decl ts with
  | some t => table t
  | none => double ts

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Verified strict p ∧ Witness strict p

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalStyleCheck
