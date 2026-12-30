import Test262TemporalDisplayEventsRender

/-!
Decode the three source forms. Array.concat creates a new array so
the second call can still use the original expectation. The other
two-call form declares its second comparison array after clearing
the first log. Both calls must use the same receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Events Hint Steps Reads events verify results)
open TemporalStringPrecision (Bound bound site)
open Objects.Temporal.Options (Field Step)
open Objects.Temporal.Rounding (Mode)
open StringPrecision (Setting Printed)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalBagEvents.lexAll

structure Call where
  options : Bag
  expected : Events
  deriving Repr, Lean.ToExpr

structure Program where
  input : Input
  calls : List Call
  deriving Repr, Lean.ToExpr

namespace Read
open TemporalBagEvents.Read (binding entries observer bag instanceDecl array empty clear compare)
open TemporalOptions.Read (strings)

def call := take [.word "instance",.dot,.word "toString",.lp]

def inlineOptions : Reader Bag := fun ts => do
  let (b,t) ← observer (← call ts)
  let t ← take [.rp,.semi] t <|> take [.comma,.rp,.semi] t
  return (b,t)

def one (log : Events) : Reader (List Call) := fun ts => do
  let (b,t) ← bag "options" ts
  let t ← take [.word "options",.rp,.semi] (← call t)
  return ([⟨b,log⟩],← compare "expected" t)

def suffix (log : Events) : Reader (List Call) := fun ts => do
  let label := "expectedForSmallestUnit"
  let t ← take [.word "expected",.dot,.word "concat",.lp,.lb] (← binding label ts)
  let (more,t) ← strings 16 t
  let (a,t) ← inlineOptions (← take [.rp,.semi] t)
  let (b,t) ← inlineOptions (← clear (← compare label t))
  return ([⟨a,log ++ more⟩,⟨b,log⟩],← compare "expected" t)

def pair (log : Events) : Reader (List Call) := fun ts => do
  let label := "expectedForFractionalSecondDigits"
  let (a,t) ← inlineOptions ts
  let (second,t) ← array label (← clear (← compare "expected" t))
  let (b,t) ← inlineOptions t
  return ([⟨a,log⟩,⟨b,second⟩],← compare label t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (log,t) ← TemporalBagEvents.Read.array "expected" ts
  let (i,t) ← TemporalBagEvents.Read.instanceDecl (← TemporalBagEvents.Read.empty t)
  let t := (TemporalBagEvents.Read.clear t).getD t
  let (calls,[]) ← Read.one log t <|> Read.suffix log t <|> Read.pair log t | none
  return ⟨i,calls⟩

end JsProof.Test262.TemporalDisplayEvents
