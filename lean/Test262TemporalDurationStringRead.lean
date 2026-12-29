import Test262TemporalDurationStringRun
import Test262TemporalTextRead

/-!
The reader covers a single string or one concatenation, both operand
orders of compare, and add/subtract methods on a saved receiver. An
immediate assertion must read exactly the const just initialized. A
diagnostic is an inert quoted string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationString
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)

open TemporalLex (take string word Reader)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

namespace Read

def name : Reader String := fun ts => do
  let (n,t) ← word ts
  guard (["instance","blank","epoch","datetime","midnight"].contains n ||
    (bytes "expected").isPrefixOf (bytes n) || (bytes "result").isPrefixOf (bytes n))
  return (n,t)

def argument : Reader Argument := fun ts => do
  let (x,t) ← string ts
  if let some t := take [.plus] t then
    let (y,t) ← string t
    return (.joined x y,t)
  return (.single x,t)

abbrev Expression := Call × Argument

def expression : Reader Expression := fun ts => do
  if let some t := take [.word "Temporal",.dot,.word "Duration",.dot] ts then
    if let some t := take [.word "from",.lp] t then
      let (a,t) ← argument t
      return ((.fromString,a),← take [.rp] t)
    let t ← take [.word "compare",.lp] t
    if let some (a,t) := argument t then
      let (other,t) ← name (← take [.comma] t)
      return ((.compare other true,a),← take [.rp] t)
    let (other,t) ← name t
    let (a,t) ← argument (← take [.comma] t)
    return ((.compare other false,a),← take [.rp] t)
  let (receiver,t) ← name ts
  let (op,t) ← word (← take [.dot] t)
  guard (op = "add" ∨ op = "subtract")
  let (a,t) ← argument (← take [.lp] t)
  return ((.arithmetic receiver (op == "subtract"),a),← take [.rp] t)

def tested : Option (String × Expression) → Reader Expression
  | none => expression
  | some (n,expr) => fun ts => do return (expr,← take [.word n] ts)

def finish (ts : Tokens) : Option Tokens := do
  let (_,t) ← string (← take [.comma] ts)
  take [.rp,.semi] t

def assertion (bound : Option (String × Expression)) : Reader Statement := fun ts => do
  let result := bound.map Prod.fst
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let ((call,arg),t) ← tested bound t
    if let some t := take [.dot,.word "epochNanoseconds",.comma] t then
      let (.big ns,t) ← TemporalConstruct.literal t | none
      return (.observe ⟨result,call,arg,.epoch ns⟩,← finish t)
    let t ← take [.comma,.number 0] t
    return (.observe ⟨result,call,arg,.zero⟩,← finish t)
  let (method,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List Helper := [.date,.dateTime,.time,.duration]
  let fn ← methods.find? (fun h => h.name == method)
  let ((call,arg),t) ← tested bound (← take [.lp] t)
  let (xs,t) ← TemporalText.Read.many fn.arity t
  return (.observe ⟨result,call,arg,.fields fn xs⟩,← finish t)

def statement : Reader Statement := fun ts => do
  if let some t := take [.word "const"] ts then
    let (n,t) ← name t
    let t ← take [.eq] t
    if let some (x,t) := TemporalConstruct.construct t then
      return (.bind n x,← take [.semi] t)
    let (expr,t) ← expression t
    return ← assertion (some (n,expr)) (← take [.semi] t)
  assertion none ts

def more : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← statement ts
    return x::(← more n t)

def method : List Statement → Option TemporalInvalid.Op
  | [] => none
  | .bind .. :: rest => method rest
  | .observe q :: _ => some q.call.op

def family : List Statement → Family
  | .bind _ x :: _ => x.family
  | _ => .duration

end Read

def parse (ts : Tokens) : Option Program := do
  let xs ← Read.more 64 ts
  return ⟨⟨Read.family xs,← Read.method xs⟩,xs⟩

end JsProof.Test262.TemporalDurationString
