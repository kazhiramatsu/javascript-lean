import Test262IteratorForeignWrapperRun

/-! Keep the local Error constructor, the two independently bound
wrapper references and the guest realm handle distinct. Pure actual
arguments may vary at every call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorForeignWrapper
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader scalar distinct)
open PrototypeGuards (consume lines bool)

abbrev lexAll := IteratorAdapt.lexAll

structure Names where
  ctor : String
  inspect : String
  first : String
  second : String

def inspector : Reader String
  | .word "function" :: .word name :: t => do
    let t ← consume [.lp,.lc,.word "done",.comma,.word "value",.rc,.comma,
      .word "expectedDone",.comma,.word "expectedValue",.rp,.lc] t
    let t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "done",.comma,
      .word "expectedDone",.rp,.semi] t
    let t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "value",.comma,
      .word "expectedValue",.rp,.semi,.rc] t
    return (name,t)
  | _ => none

def methods (ctor : String) (t : Input) : Option (Bool × Input) := do
  let .word b :: t ← consume [.lc,.word "next",.lp,.word "value",.rp,.lc,.word "return",
    .lc,.word "done",.colon] t | none
  let t ← consume [.comma,.word "value",.colon,.word "arguments",.dot,.word "length",
    .rc,.semi,.rc,.comma] t
  let t ← consume [.word "return",.lp,.rp,.lc,.word "throw",.word "new",.word ctor,
    .lp,.rp,.semi,.rc,.comma] t
  let t ← consume [.word "throw",.colon,.lp,.word "value",.rp,.arrow,.lp,.lc,.word "done",
    .colon,.word "true",.comma,.word "value",.rc,.rp,.comma,.rc,.semi] t
  return (← bool b,t)

def setupNames : Reader (Names × Bool)
  | .word "class" :: .word ctor :: .word "extends" :: .word "Error" :: .lc :: .rc :: t => do
    let (inspect,.word "const" :: .word iter :: .eq :: t) ← inspector t | none
    let (done,.word "const" :: .word first :: .eq :: t) ← methods ctor t | none
    let wrapper := [.word "Iterator",.dot,.word "from",.lp,.word iter,.rp,.semi]
    let (g,.word "const" :: .word second :: .eq :: t) ← IteratorRealmError.guest (← consume wrapper t)
      | none
    guard (distinct [ctor,inspect,iter,first,g,second])
    let t ← consume (.word g :: .dot :: wrapper) t
    return ((⟨ctor,inspect,first,second⟩,done),t)
  | _ => none

def actuals : Nat → Reader (List Values.Datum)
  | 0,_ => none
  | _ + 1,.rp :: t => some ([],t)
  | fuel + 1,.comma :: t => do
    let (x,t) ← scalar t
    let (more,t) ← actuals fuel t
    return (x :: more,t)
  | _,_ => none

def item (n : Names) (t : Input) : Option (Observation × Input) := do
  let t ← consume [.word n.inspect,.lp,.word n.first,.dot,.word "next",.dot,.word "call",
    .lp,.word n.second] t
  let (args,.comma :: .word b :: .comma :: t) ← actuals 24 t | none
  let (v,.rp :: .semi :: t) ← scalar t | none
  return (⟨args,← bool b,v⟩,t)

def observations (n : Names) : Nat → Input → Option (List Observation)
  | 0,_ => none
  | fuel + 1,ts => do
    if let .word "assert" :: t := ts then
      let [] ← consume [.dot,.word "throws",.lp,.word n.ctor,.comma,.word n.first,.dot,
        .word "return",.dot,.word "bind",.lp,.word n.second,.rp,.rp,.semi] t | none
      return []
    let (o,rest) ← item n ts
    return o :: (← observations n fuel rest)

def decode (ts : Input) : Option Program := do
  let ((n,b),t) ← setupNames ts
  let xs ← observations n 32 t
  guard (!xs.isEmpty)
  return ⟨b,xs⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorForeignWrapper
