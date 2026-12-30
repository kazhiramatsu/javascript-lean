import Test262IntlLocaleInfoLoops

/-!
Neither getter-shaped syntax nor access on an unrelated
binding is part of the language. Repeated calls use the same tag and
the same method and produce distinct array objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleInfo
open Values Objects


open Intl.Info (Tag)
open PromiseMethod (take)
namespace Read

def arrays (t : Tokens) : Option Program := do
  if let some (x,t) := call "getHourCycles" t then
    let [] ← take [.rp,.rp,.semi] t | none
    return .cycles x
  let zones := (call "getTimeZones" t).isSome
  let method := if zones then "getTimeZones" else "getCalendars"
  let (x,t) ← call method t
  let t ← take [.rp,.rp,.semi,.word "assert",.lp] t
  let [] ← positive (← take (base (.str x.raw) method) t) | none
  return if zones then .zones x else .calendars x

def protop (t : Tokens) : Option Program := do
  let same ← take [.word "assert",.dot,.word "sameValue",.lp] t
  if let some (x,t) := call "getTimeZones" same then
    let [] ← take [.comma,.word "undefined",.rp,.semi] t | none
    return .noZones x
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp] same
  let week := (call "getWeekInfo" t).isSome
  let (x,t) ← call (if week then "getWeekInfo" else "getTextInfo") t
  let [] ← take [.rp,.comma,.word "Object",.dot,.word "prototype",.rp,.semi] t | none
  return if week then .week x else .text x

def numbering (t : Tokens) : Option Program := do
  let (x,t) ← call "getNumberingSystems" t
  let ⟨.number n,_⟩::⟨.comma,_⟩::⟨.str _,_⟩::tail ← take [.semi,.word "assert",.dot,.word "sameValue",
    .lp,.word "Object",.dot,.word "getPrototypeOf",.lp,.word "numberingSystems",.rp,.comma,.word "Array",
    .dot,.word "prototype",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "numberingSystems",
    .dot,.word "length",.comma] t | none
  let [] ← take [.rp,.semi] tail | none
  return .numbering x n

def sorted (t : Tokens) : Option Program := do
  let (x,t) ← call "getTimeZones" t
  let [] ← take [.semi,.word "assert",.dot,.word "compareArray",.lp,.word "output",.comma,.lb,
    .word "...",.word "output",.rb,.dot,.word "sort",.lp,.rp,.rp,.semi] t | none
  return .sortedZones x

end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "const",.word "output",.eq] ts then
    if let some p := Read.cycles t then return p
    return ← Read.sorted t
  if let some t := take [.word "var",.word "numberingSystems",.eq] ts then
    return ← Read.numbering t
  if let some t := take [.word "assert",.lp,.word "Array",.dot,.word "isArray",.lp] ts then
    return ← Read.arrays t
  if let ⟨.word "var",_⟩::_ := ts then return ← Read.loop ts
  Read.protop ts

end JsProof.Test262.IntlLocaleInfo
