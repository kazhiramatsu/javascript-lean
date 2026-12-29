import Test262HTMLDDANullishTerms

/-! Read the stateful part of the Script, a fixed number of complete
eval statements per group, and the final optional accesses. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDANullish
open GeneratorMeta (V flag)
open BoundInvocation (Reader)
open PrototypeGuards (consume)

def readCount (left : Left) (ts : Input) : Option (Count × Input) := do
  let .number expected :: .rp :: .semi :: rest ← consume [.word "??",.word "obj",.dot,.word "x",
    .semi,.word "shouldBe",.lp,.word "obj",.dot,.word "count",.comma] ts | none
  return (⟨left,expected⟩,rest)

def readEffects (ts : Input) : Option Program := do
  let .str result :: .semi :: .rc :: .rc :: .semi :: t ← consume [.word "const",.word "obj",.eq,.lc,
    .word "count",.colon,.number 0,.comma,.word "get",.word "x",.lp,.rp,.lc,.word "this",.dot,
    .word "count",.increment,.semi,.word "return"] ts | none
  let .word "false" :: t := t | none
  let (a,.word "null" :: t) ← readCount (.constant (flag false)) t | none
  let (b,.word "obj" :: .dot :: .word "x" :: t) ← readCount (.constant (.primitive .null)) t | none
  let (c,[]) ← readCount .access t | none
  return .effects result [a,b,c]

def readCall (bad : Bool) : Reader EvalCall
  | .word name :: .lp :: .str code :: .rp :: .semi :: rest => do
    guard (name == (if bad then "shouldThrowSyntaxError" else "shouldNotThrow"))
    return (⟨code,bad⟩,rest)
  | _ => none

def readCalls (bad : Bool) (n : Nat) (ts : Input) : Option Program := do
  let (xs,[]) ← many (readCall bad) n ts | none
  return .evals xs

def readBase : Reader Base
  | .word "null" :: t => some (.empty,t)
  | .lp :: .lc :: .rc :: .rp :: t => some (.object none,t)
  | .lp :: .lc :: .word "x" :: .colon :: t => do
    let (v,.rc :: .rp :: t) ← literal t | none
    return (.object (some v),t)
  | .lp :: .lp :: .rp :: .arrow :: t => do
    let (v,.rp :: t) ← literal t | none
    return (.arrow v,t)
  | _ => none

def readAccess : Reader Access
  | .word "x" :: t => some (.named,t)
  | .lp :: .rp :: t => some (.call,t)
  | .lb :: .word "null" :: .word "?." :: .word "a" :: .word "??" :: .str k :: .rb :: t =>
    some (.computed k,t)
  | .lp :: .word "null" :: .word "?." :: .word "a" :: .word "??" :: .str v :: .rp :: t =>
    some (.argument v,t)
  | _ => none

def allowed : Base → Access → Bool
  | .empty, _ => true
  | .object _,.named | .object _,.computed _ => true
  | .arrow _,.call | .arrow _,.argument _ => true
  | _,_ => false

def readChain (ts : Input) : Option (Chain × Input) := do
  let .word "shouldBe" :: .lp :: t := ts | none
  let (base,.word "?." :: t) ← readBase t | none
  let (access,t) ← readAccess t
  guard (allowed base access)
  let (rhs,t) ← rightOperand t
  let (answer,t) ← expect t
  return (⟨base,access,rhs,answer⟩,t)

def readChains (ts : Input) : Option Program := do
  let (chains,[]) ← many readChain 7 ts | none
  return .optionalChains chains

end JsProof.Test262.HTMLDDANullish
