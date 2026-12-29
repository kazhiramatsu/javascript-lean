import Test262TemporalPrecisionProgram
import Test262CompoundNumbers

/-!
Read constructor arguments and the four precision fields from source.
An exact power of ten is an integer literal in the internal token
stream. The decimal addend is converted to binary64 separately and the
sum uses JavaScript Number addition before the increment is truncated.
The arrow token retains the line break restriction.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open Precision (Fields Settings)
open TemporalLex (Reader take word string arrow endTest)

abbrev Tokens := TemporalLex.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'1'::'e'::'9'::cs => do
    guard (!cs.head?.any idPart)
    return ⟨.js (.number (10 ^ 9)),line⟩ :: (← scan fuel false cs)
  | fuel+1,line,c::cs => do
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported difference option token"

namespace Read

def number : Reader Number
  | ⟨.js (.number n),_⟩::t => some (.ofNat n,t)
  | ⟨.js (.tenths n d),_⟩::t => do
    return (← Decimal.ofRatio false (10*n+d) 10,t)
  | _ => none

def amount : Reader Number := fun ts => do
  let (n,t) ← number ts
  if let some u := take [.plus] t then
    let (m,t) ← number u
    return (← Compound.ArithmeticNumber.sum n m,t)
  return (n,t)

def value : Reader V
  | ⟨.js (.word "undefined"),_⟩::t => some (.undef,t)
  | ⟨.js (.str s),_⟩::t => some (.primitive (.text s),t)
  | ts => do
    let (v,u) ← amount ts
    return (.primitive (.number v),u)

def fieldName : String → Option Field
  | "largestUnit" => some .largestUnit
  | "smallestUnit" => some .smallestUnit
  | "roundingIncrement" => some .roundingIncrement
  | "roundingMode" => some .roundingMode
  | _ => none

def entries (acc : Entries) : Nat → Reader Entries
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some u := take [.rc] ts then return (acc,u)
    let (name,t) ← word ts
    let k ← fieldName name
    let (v,t) ← value (← take [.colon] t)
    let acc := (k,v)::acc
    if let some t := take [.rc] t then return (acc,t)
    entries acc n (← take [.comma] t)

def options (ts : Tokens) : Option (Bag × Tokens) := do
  if let some t := take [.rp] ts then return (.absent,t)
  let t ← take [.comma] ts
  if let some t := take [.word "undefined",.rp] t then return (.missing,t)
  if let some t := take [.lp,.rp] t then
    return (.emptyFunction,← take [.lc,.rc,.rp] (← arrow t))
  let (xs,u) ← entries [] 8 (← take [.lc] t)
  return (.literal xs,← take [.rp] u)

def source (ts : Tokens) : Option (Source × Tokens) := do
  if let some (x,t) := TemporalConstruct.construct ts then return (.constructor x,t)
  if let some t := take [.word "Temporal",.dot,.word "PlainDate",.dot,.word "from",.lp] ts then
    let (raw,t) ← string t
    return (.fromDate raw,← take [.rp] t)
  let t ← take [.word "Temporal",.dot,.word "PlainTime",.dot,.word "from",.lp] ts
  let (raw,t) ← string t
  return (.fromTime raw,← take [.rp] t)

def method : String → Option Bool
  | "since" => some true
  | "until" => some false
  | _ => none

def instanceName (s : String) := ["earlier","later","later1","later2","instance",
  "d1","d2","i1","i2","plainDate1","plainDate2","plainDate3","plainDate4","plainDate5","plainDate6",
  "dt1","dt2","datetime","time",
  "one","two","three"].contains s

def resultName (s : String) := ["explicit","implicit","lambda","result","result1","result2",
  "result3","result4","result5","result6",
  "explicit1","implicit1","explicit2","implicit2","explicit3","implicit3"].contains s

structure Args where
  inlineReceiver : Option Source
  inlineSource : Option Source
  receiver : String
  operand : String
  since : Bool
  bag : Bag

def operand (tmp : String) (ts : Tokens) : Option (Option Source × String × Tokens) := do
  if let some (x,t) := word ts then
    if instanceName x then return (none,x,t)
  let (v,t) ← source ts
  return (some v,tmp,t)

def operation (t : Tokens) : Option (Args × Tokens) := do
  let (recv,x,t) ← operand "#receiver" t
  let (op,t) ← word (← take [.dot] t)
  let back ← method op
  let (other,y,t) ← operand "#operand" (← take [.lp] t)
  let (b,t) ← options t
  return (⟨recv,other,x,y,back,b⟩,t)

end Read

end JsProof.Test262.TemporalPrecision
