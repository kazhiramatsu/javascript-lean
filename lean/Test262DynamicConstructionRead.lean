import Test262DynamicConstructionRun

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DynamicConstruction
open BoundInvocation (Reader Input)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def strings : Nat → Reader (List Values.Text)
  | _, .str s :: .rp :: ts => some ([s],ts)
  | n+1, .str s :: .comma :: ts => do
    let (xs,tail) ← strings n ts
    return (s::xs,tail)
  | _,_ => none

def build : Reader Build
  | .word "new" :: .word "Function" :: .lp :: ts => do
    let (xs,t) ← strings ts.length ts
    return (⟨.construct,xs⟩,t)
  | .word "Function" :: .lp :: ts => do
    let (xs,t) ← strings ts.length ts
    return (⟨.call,xs⟩,t)
  | _ => none

def actuals : Nat → Reader (List DynamicFunction.Scalar)
  | _, .rp :: ts => some ([],ts)
  | 0, _ => none
  | n+1, ts => do
    let (s,rest) ← scalar ts
    match rest with
    | .rp :: t => return ([s],t)
    | .comma :: t =>
      let (xs,u) ← actuals n t
      return (s::xs,u)
    | _ => none

def constant (q : Query) (ts : Input) : Option (Claim × Input) := do
  let (d,rest) ← BoundInvocation.scalar ts
  return (⟨q,some d⟩,← finish rest)

def beginAssert := consume [.word "assert",.dot,.word "sameValue",.lp]

def afterCall : Reader Claim
  | .word "typeof" :: .word x :: .comma :: ts => do
    guard (BoundInvocation.identifier x)
    constant (.globalType x) ts
  | .word x :: .comma :: ts => do
    guard (BoundInvocation.identifier x)
    constant (.global x) ts
  | _ => none

def afterNew (ctor obj : String) : Reader Claim
  | .word "typeof" :: .word x :: .comma :: ts => do
    guard (obj == x)
    constant .typeOf ts
  | .word x :: .dot :: .word "constructor" :: .comma :: .word other :: ts => do
    guard (obj == x && ctor == other)
    return (⟨.member "constructor",none⟩,← finish ts)
  | .word x :: .dot :: .word field :: .comma :: ts => do
    guard (obj == x && BoundInvocation.identifier field)
    constant (.member field) ts
  | _ => none

def claims (read : Reader Claim) : Nat → Input → Option (List Claim)
  | _, [] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,rest) ← read (← beginAssert ts)
    return c :: (← claims read n rest)

def direct : Reader Build
  | .lp :: ts => do
    let (spec,.rp :: .lp :: tail) ← build ts | none
    return (spec,tail)
  | ts => do
    let (⟨.call,xs⟩,.lp :: tail) ← build ts | none
    return (⟨.call,xs⟩,tail)

def constructArgs : Reader (List DynamicFunction.Scalar)
  | .semi :: ts => some ([],ts)
  | .lp :: ts => do
    let (xs,.semi :: rest) ← actuals ts.length ts | none
    return (xs,rest)
  | _ => none

def decode : Input → Option Program
  | .word "var" :: .word ctor :: .eq :: ts => do
    let (spec,.semi :: .word "var" :: .word obj :: .eq :: .word "new" ::
      .word ref :: tail) ← build ts | none
    guard (ref == ctor && BoundInvocation.distinct [ctor,obj])
    let (args,next) ← constructArgs tail
    let c::cs ← claims (afterNew ctor obj) next.length next | none
    return ⟨spec,args,.construct,c::cs⟩
  | ts => do
    let (spec,next) ← direct (← beginAssert ts)
    let (args,.comma :: tail) ← actuals next.length next | none
    let (c,rest) ← constant .returned tail
    return ⟨spec,args,.call,c :: (← claims afterCall rest.length rest)⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.DynamicConstruction
