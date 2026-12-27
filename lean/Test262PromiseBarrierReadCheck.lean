import Test262PromiseBarrierSyntax

/-!
All names are resolved by the admitted lexical environment. Both the body and the observed value are read. Optional messages must be string literals. A settled record specifies exactly status and the field selected by that status.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier.Read
open PromiseMethod (take message)
open Values

structure Env where
  count : String := "callCount"
  dual : Bool := false
  seq : Bool := false
  valuesArray : Bool := false
  errorArray : Bool := false
  expected : Option (List Answer) := none
  -- Only the designated callback has a parameter named values or error.
  arg : Option String := none
  localPair : Option (String × String) := none
  cap : Option (String × Bool) := none
  bindings : List (String × Key) := []
  deriving Repr

def literal : Reader Atom
  | ⟨.str s,_⟩ :: ts => some (.string s,ts)
  | ⟨.number n,_⟩ :: ts => some (.number n,ts)
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | _ => none

def record : Reader Answer := fun ts => do
  let ⟨.str status,_⟩ :: t ← take [.lc,.word "status",.colon] ts | none
  let reject ←
    if status == (JsProof.bytes "fulfilled").map Char.toNat then some false
    else if status == (JsProof.bytes "rejected").map Char.toNat then some true
    else none
  let t ← take [.comma,.word (if reject then "reason" else "value"),.colon] t
  let (v,t) ← literal t
  return (⟨reject,v⟩,← take [.rc] t)

def recordList : Nat → Reader (List Answer)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← record ts
    if let some tail := take [.rb] t then return ([x],tail)
    let (more,rest) ← recordList n (← take [.comma] t)
    return (x :: more,rest)

def expectedList : Reader (List Answer) := fun ts => do
  recordList 16 (← take [.lb] ts)

def arrayRef (e : Env) : Reader ArrayRef
  | ⟨.word "values",_⟩ :: ts => if e.arg == some "values" then some (.values,ts) else none
  | ⟨.word "error",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "errors",_⟩ :: ts =>
    if e.arg == some "error" then some (.errors,ts) else none
  | ⟨.word "valuesArray",_⟩ :: ts => if e.valuesArray then some (.valuesArray,ts) else none
  | ⟨.word "errorArray",_⟩ :: ts => if e.errorArray then some (.errorArray,ts) else none
  | _ => none

def binding (name : String) : List (String × Key) → Option Key
  | [] => none
  | (x,k) :: xs => if x == name then some k else binding name xs

def resolve (e : Env) (name : String) : Option Ref := do
  if let some (p,q) := e.localPair then
    if name == p then return .current false
    if name == q then return .current true
  if let some (x,r) := e.cap then
    if x == name then return .capability r
  return .saved (← binding name e.bindings)

def expectedNumber : Reader Nat
  | ⟨.comma,_⟩ :: ⟨.number n,_⟩ :: ts => do return (n,← message ts)
  | _ => none

def compareRef (e : Env) (same : Bool) : Reader Observation
  | ⟨.word x,_⟩ :: ⟨.comma,_⟩ :: ⟨.word y,_⟩ :: ts => do
    return (.same (← resolve e x) (← resolve e y) same,← message ts)
  | _ => none

def compareValue (e : Env) : Reader Observation := fun ts => do
  let ⟨.word name,_⟩ :: t := ts | none
  if !e.dual && name == e.count then
    let (n,t) ← expectedNumber t
    return (.count n,t)
  if e.dual && (name == "callCount1" || name == "callCount2") then
    let (n,t) ← expectedNumber t
    return (.called (name == "callCount2") n,t)
  if name == "sequence" && e.seq then
    let (n,t) ← expectedNumber (← take [.dot,.word "length"] t)
    return (.sequenceLength n,t)
  if let some (src,t) := arrayRef e ts then
    if let some tail := take [.dot,.word "length"] t then
      let (n,tail) ← expectedNumber tail
      return (.length src n,tail)
    let ⟨.number i,_⟩ :: t ← take [.lb] t | none
    let (v,t) ← literal (← take [.rb,.comma] t)
    return (.index src i v,← message t)
  compareRef e true ts

def check (e : Env) : Reader Observation := fun ts => do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    return ← compareValue e t
  if let some t := take [.word "assert",.dot,.word "notSameValue",.lp] ts then
    return ← compareRef e false t
  if let some t := take [.word "assert",.lp,.word "Array",.dot,.word "isArray",.lp] ts then
    let (src,t) ← arrayRef e t
    let t := match t with
      | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => rest
      | _ => t
    return (.array src,← message (← take [.rp] t))
  if let some t := take [.word "assert",.lp,.word "error",.word "instanceof",
      .word "AggregateError"] ts then
    guard (e.arg == some "error")
    return (.aggregate,← message t)
  if let some t := take [.word "checkSequence",.lp,.word "sequence"] ts then
    guard e.seq
    return (.sequence,← message t)
  let (src,t) ← arrayRef e (← take [.word "checkSettledPromises",.lp] ts)
  let t ← take [.comma] t
  let (expected,rest) ←
    if let some tail := take [.word "expected"] t then do
      pure (← e.expected,tail)
    else expectedList t
  return (.settled src expected,← message rest)

end JsProof.Test262.PromiseBarrier.Read
