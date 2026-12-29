import Test262TemporalDurationOperandRun

/-!
Each constructor binds a fresh lexical name. A method call must use those
exact names in scope. A trailing identity assertion refers to the returned
object and to the operand passed to the method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOperand
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalDurationString (Make Stored Ambient Expect Observed Converted allocate make_duration agree observed)

open TemporalLex (take word string Reader)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

namespace Read

def bind : Reader (String × Input) := fun ts => do
  let (name,t) ← word (← take [.word "const"] ts)
  guard (["blank","blank1","blank2","orig","d","dt","ym","instant","t"].contains name)
  let (x,t) ← TemporalConstruct.construct (← take [.eq] t)
  return ((name,x),← take [.semi] t)

def call : Reader (Action × Input × String) := fun ts => do
  let ((n,x),t) ← bind ts
  let prefixTokens := [Runtime.Lexeme.word "const",.word "result",.eq]
  if let some t := take prefixTokens t then
    let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "from",
      .lp,.word n,.rp,.semi] t
    return ((.copy,x,n),t)
  let ((m,y),t) ← bind t
  guard (m ≠ n)
  let t ← take prefixTokens t
  let (method,t) ← word (← take [.word n,.dot] t)
  guard (method = "add" ∨ method = "subtract")
  let t ← take [.lp,.word m,.rp,.semi] t
  return ((.shift x (method == "subtract"),y,m),t)

def expected : Reader Expect := fun ts => do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
      .word "epochNanoseconds",.comma] ts then
    let (.big n,t) ← TemporalConstruct.literal t | none
    return (.epoch n,← TemporalDurationString.Read.finish t)
  let (method,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List Helper := [.date,.dateTime,.time,.yearMonth,.duration]
  let fn ← methods.find? (fun h => h.name == method)
  let (xs,t) ← TemporalText.Read.many fn.arity (← take [.lp,.word "result"] t)
  return (.fields fn xs,← TemporalDurationString.Read.finish t)

def tailCheck (arg : String) (t : Tokens) : Option Bool := do
  if t.isEmpty then return false
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "result",.comma,.word arg] t
  let [] ← TemporalDurationString.Read.finish t | none
  return true

end Read

def parse (ts : Tokens) : Option Program := do
  let ((act,arg,name),t) ← Read.call ts
  let (expected,t) ← Read.expected t
  return ⟨act,arg,expected,← Read.tailCheck name t⟩

end JsProof.Test262.TemporalDurationOperand
