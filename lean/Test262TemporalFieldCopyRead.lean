import Test262TemporalFieldCopyProgram
import Test262TemporalRelationsReadValue
import Test262TemporalTextRead

/-!
Parse primitive record fields in property creation order, with the last assignment winning. Check named receiver, optional result and all helper and getter arguments, including statement boundaries.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready New)
open TemporalTypes (Part Clean)
open TemporalHelpers (Helper)
open Rounding (Civil)
open TemporalLex (take word arrow endTest Reader)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

namespace Read

def identifier : Reader String := fun ts => do
  let (name,t) ← word ts
  guard (TemporalRelations.Parser.localId name && name != "TemporalHelpers")
  return (name,← take [.eq] t)

def entries (acc : Bag) : Nat → Reader Bag
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (name,t) ← word ts
    let k ← TemporalTypes.part name
    let (v,t) ← TemporalText.Read.expected (← take [.colon] t)
    let xs := (k,v)::acc
    if let some t := take [.rc] t then return (xs,t)
    entries xs n (← take [.comma] t)

def update (name : String) : Reader (Bag × Form) := fun ts => do
  let (xs,t) ← entries [] 24 (← take [.word name,.dot,.word "with",.lp,.lc] ts)
  if let some u := take [.rp] t then return ((xs,.omitted),u)
  if let some u := take [.comma,.lc,.rc,.rp] t then return ((xs,.object),u)
  let t ← arrow (← take [.comma,.lp,.rp] t)
  return ((xs,.function),← take [.lc,.rc,.rp] t)

def beginHelper : Reader Helper := fun ts => do
  let (name,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List Helper := [.duration,.date,.dateTime,.time,.monthDay,.yearMonth]
  let fn ← methods.find? (fun h => h.name == name)
  return (fn,← take [.lp] t)

def arguments (fn : Helper) : Reader (List Literal) := fun ts => do
  let (args,t) ← TemporalText.Read.many fn.arity ts
  return (args,← endTest t)

def assertion (name : String) : Reader (Helper × List Literal) := fun ts => do
  let (fn,t) ← beginHelper ts
  let (args,t) ← arguments fn (← take [.word name] t)
  return ((fn,args),t)

def helperTask (mutable : Bool) (name : String) : Reader Task := fun ts => do
  if let some t := take [.word "const"] ts then
    guard (!mutable)
    let (dst,t) ← identifier t
    let ((xs,m),t) ← update name t
    let ((fn,args),t) ← assertion dst (← take [.semi] t)
    return (⟨xs,m,some dst,.helper fn args⟩,t)
  let (fn,t) ← beginHelper ts
  let ((xs,m),t) ← update name t
  let (args,t) ← arguments fn t
  return (⟨xs,m,none,.helper fn args⟩,t)

def sequence (mutable : Bool) (name : String) : Nat → Tokens → Option (List Task)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← helperTask mutable name ts
    return q :: (← sequence mutable name n t)

def probes (name : String) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (field,t) ← word (← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.dot] ts)
    let k ← TemporalTypes.part field
    let (.integer v,t) ← TemporalText.Read.expected (← take [.comma] t) | none
    return ⟨k,v⟩ :: (← probes name n (← endTest t))

def zoned (name : String) (ts : Tokens) : Option Task := do
  let (dst,t) ← identifier (← take [.word "const"] ts)
  let ((xs,m),t) ← update name t
  let ps ← probes dst 16 (← take [.semi] t)
  return ⟨xs,m,some dst,.numbers ps⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let (kw,t) ← word ts
  guard (kw == "let" || kw == "const")
  let mutable := kw == "let"
  let (name,t) ← Read.identifier t
  let (src,t) ← TemporalConstruct.construct t
  let t ← take [.semi] t
  if src.family = .zonedDateTime then
    guard (!mutable)
    return ⟨false,name,src,none,[← Read.zoned name t]⟩
  if let some (first,u) := Read.assertion name t then
    return ⟨mutable,name,src,some first,← Read.sequence mutable name 24 u⟩
  return ⟨mutable,name,src,none,← Read.sequence mutable name 24 t⟩

end JsProof.Test262.TemporalFieldCopy
