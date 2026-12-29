import Test262TemporalTableMonthRun

/-!
Only literal rows and the exact Object.entries loop are admitted. The
closing brace may follow a final comma. Numeric suffixes and spread
properties cannot be interpreted as part of the next row.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable
open TemporalLex (Tokens Reader take)

def afterRow (read : Reader α) : Nat → Reader (List α)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rc] ts then return ([],t)
    let t ← take [.comma] ts
    if let some u := take [.rc] t then return ([],u)
    let (a,t) ← read t
    let (xs,t) ← afterRow read n t
    return (a :: xs,t)

namespace Months
open TemporalMonth.Parser (row inner construct indexed)

def parse (ts : Tokens) : Option Months := do
  let (c,none,t) ← TemporalYear.Parser.source ts | none
  guard (!c.compact)
  let t ← take [.word "const",.word "sampleYears",.eq,.lc] t
  let (a,t) ← row t
  let (b,t) ← row (← take [.comma] t)
  let (tail,t) ← afterRow row 128 t
  let t ← take [.semi,.word "for",.lp,.word "var",.lb,.word "year",.comma,
    .word "daysInMonth",.rb,.word "of",.word "Object",.dot,.word "entries",.lp,
    .word "sampleYears",.rp,.rp,.lc] t
  let (limit,t) ← inner true t
  let (k,t) ← construct t
  indexed false t
  return ⟨⟨c,k,a,b,.entries,limit⟩,tail⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts x, LexedWith TemporalMonth.lexAll strict effective ts ∧ parse ts = some x ∧ Verified strict x

theorem pass {src header body : String} {ts : Tokens} {x : Months}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : TemporalMonth.lexAll body = .ok ts) (parsed : parse ts = some x)
    (ok : x.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,x,lexedWith _ raw comment tokens strict,parsed,verified ok strict⟩

end Months
end JsProof.Test262.TemporalTable
