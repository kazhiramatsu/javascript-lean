import Test262JSONBigIntSyntax

/-! Read an explicit helper taking a replacement, key and value. The
helper's assertions become runtime guards on the actual call sequence.
The arrow evaluates the primitive or boxed replacement before calling
the helper. The helper can return only its first argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONBigInt
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

structure Helper where
  counter : String
  function : String
  before : Nat
  expected : Int

def counterTest (name : String) (ts : Input) : Option (Nat × Input) := do
  let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word name,.increment,.comma] ts
  let .number n :: ts := ts | none
  return (n,← finish ts)

def helper : Reader Helper
  | .word "let" :: .word name :: .semi :: .word "function" :: .word helperName :: .lp ::
      .word output :: .comma :: .word key :: .comma :: .word value :: .rp :: .lc :: ts => do
    guard (BoundInvocation.distinct [name,helperName,output,key,value])
    let (before,ts) ← counterTest name ts
    let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word value,.comma] ts
    let (test,ts) ← literal ts
    let ts ← consume [.word "return",.word output,.semi,.rc] (← finish ts)
    return (⟨name,helperName,before,test⟩,ts)
  | _ => none

def instrument (h : Helper) (ts : Input) : Option (Statement × Input) := do
  let (origin,ts) ← assignmentHead none ts
  let (count,.word "return" :: ts) ← counterTest h.counter ts | none
  let (output,.semi :: .rc :: .semi :: ts) ← literal ts | none
  return (.define origin (.mark count output),ts)

def replacement : Reader (Bool × Int)
  | .word "Object" :: .lp :: ts => do
    let (v,.rp :: tail) ← literal ts | none
    return ((true,v),tail)
  | ts => do
    let (v,tail) ← literal ts
    return ((false,v),tail)

def repl (h : Helper) : Reader Replacer
  | .lp :: .word key :: .comma :: .word value :: .rp :: .arrow :: .word fn :: .lp :: ts => do
    guard (fn = h.function && BoundInvocation.distinct [key,value,fn,h.counter])
    let ((wrap,output),ts) ← replacement ts
    let ts ← consume [.comma,.word key,.comma,.word value,.rp] ts
    return (⟨h.before,h.expected,wrap,output⟩,ts)
  | _ => none

def counted (h : Helper) (ts : Input) : Option (Program × Input) := do
  let .number start :: .semi :: ts ← consume [.word h.counter,.eq] ts | none
  let ts ← consume [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp,.arrow,.word "JSON",.dot,.word "stringify",.lp] ts
  let (x,.comma :: ts) ← expression none [] ts | none
  let (r,.rp :: ts) ← repl h ts | none
  let .number n :: ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word h.counter,.comma]
    (← finish ts) | none
  return ([.reset start,.test x (some r) .typeError,.count n],← finish ts)

def sections (h : Helper) : Nat → Input → Option Program
  | 0,_ => none
  | n+1,ts => do
    let (items,ts) ← counted h ts
    if ts.isEmpty then return items
    return items ++ (← sections h n ts)

def ordered (ts : Input) : Option Program := do
  let (h,ts) ← helper ts
  let (installHook,ts) ← instrument h ts
  return installHook :: (← sections h 65 ts)

end JsProof.Test262.JSONBigInt
