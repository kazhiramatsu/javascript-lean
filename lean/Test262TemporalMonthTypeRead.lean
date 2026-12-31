import Test262TemporalMonthTypeRun
import Test262TemporalMonthPriorityLex

/-!
Read primitive array elements and the own toString arrow. Restrict year and monthCode to their shorthand bindings and require the symbol guard in the diagnostic. Only the monthCode placeholder in the field list is substituted on each visit.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii str)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan prepared)
open TemporalISOResolution (Context site keys supported leading)
open Conversion (toStringKey)
open Values (Datum)
open Assign (lengthKey indexKey)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalMonthPriority.lexAll

open TemporalLex (Reader take word string arrow family)

namespace Read

def natural : Reader Nat
  | ⟨.js (.number x),_⟩::t => some (x,t)
  | _ => none

def sample : Reader Sample
  | ⟨.js (.number x),_⟩::t => some (.number x,t)
  | ⟨.big x,_⟩::t => some (.big x,t)
  | ⟨.js (.word "true"),_⟩::t => some (.flag true,t)
  | ⟨.js (.word "false"),_⟩::t => some (.flag false,t)
  | ⟨.js (.word "null"),_⟩::t => some (.null,t)
  | ts => do
    if let some t := take [.word "Symbol",.lp,.rp] ts then return (.symbol,t)
    let t ← arrow (← take [.lc,.word "toString",.colon,.lp,.rp] ts)
    let (n,t) ← natural t
    return (.box n,← take [.rc] t)

def values : Nat → Reader (List Sample)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (x,t) ← sample ts
    if let some t := take [.rb,.semi] t then return ([x],t)
    let (rest,t) ← values n (← take [.comma] t)
    return (x::rest,t)

def fields (year : Nat) (acc : Bag) : Nat → Reader Bag
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rc] ts then return (acc,t)
    let (name,t) ← word ts
    let k ← TemporalTypes.part name
    let (v,t) ← (match k with
      | .monthCode => some (Atom.text [],t)
      | .year => some (Atom.int year,t)
      | _ => do TemporalTypes.Read.fieldValue (← take [.colon] t))
    if let some t := take [.rc] t then return ((k,v)::acc,t)
    fields year ((k,v)::acc) n (← take [.comma] t)

def diagnostic (ts : Tokens) : Option Tokens := do
  let (kind,t) ← string (← take [.rp,.comma,.word "typeof",.word "monthCode",.same] ts)
  guard (kind = ascii "symbol")
  let (_,t) ← string (← take [.word "#?"] t)
  take [.colon,.word (TemporalInvalid.tag 1),.rp,.semi,.rc] t

end Read

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← Read.values 48 (← take [.word "const",.word "monthCodeValues",.eq,.lb] ts)
  let (year,t) ← Read.natural (← take [.word "const",.word "year",.eq] t)
  let t ← take [.semi,.word "for",.lp,.word "const",.word "monthCode",.word "of",
    .word "monthCodeValues",.rp,.lc] t
  let (expected,t) ← TemporalTypes.Read.start t
  let (f,t) ← family t
  let (fields,t) ← Read.fields year [] 12 (← take [.dot,.word "from",.lp,.lc] t)
  let [] ← Read.diagnostic t | none
  return ⟨xs,year,⟨f,fields,expected⟩⟩

end JsProof.Test262.TemporalMonthType
