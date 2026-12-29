import Test262IteratorPowerNumbers

/-! Require a real ** token. The one optional semicolon occurs
between values() and a fresh const declaration on a later line.
All observations bind the indices of the actual pushed array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorPower
open BoundInvocation (Reader distinct scalar)
open PrototypeGuards (consume lines)
open JsProof.Test262.Runtime (Tokens Lexeme)

def part (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '*','*'::'='::_ => none
  | '*','*'::ts => some (.symbol (.word "**"),ts)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Tokens → Option Tokens
  | _,_,[],rev => some rev.reverse
  | 0,_,_::_,_ => none
  | fuel+1,line,c::cs,rev => do
    let (token,rest) ← part line c cs
    scan fuel token.after rest (token.emit line rev)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan cs.length true cs [] | reject "syntax" "unsupported iterator exponent token"
  return ts

def asi : Tokens → List Lexeme
  | ⟨.rp,_⟩ :: ⟨.word "const",true⟩ :: rest => .rp :: .semi :: .word "const" :: asi rest
  | t :: ts => t.lexeme :: asi ts
  | [] => []

def assertion (name : String) (i : Nat) : Reader Values.Datum := fun ts => do
  let t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word name,.lb,.number i,.rb,.comma] ts
  let (d,t) ← scalar t
  return (d,← PrototypeGlobals.finish t)

def decode (ts : List Lexeme) : Option Program := do
  let (iter,t) ← IteratorMapped.declaration ts
  let ([x,y,z],.semi :: t) ← IteratorEager.literal t | none
  let (items,t) ← IteratorMapped.declaration t
  let .word item :: t ← consume [.lb,.rb,.semi,.word "for",.lp,.word "const"] t | none
  let (param,t) ← IteratorLazy.param (← consume [.word "of",.word iter,.dot,.word "map",.lp] t)
  let .number e :: .rp :: .rp :: .lc :: t ← consume [.word param,.word "**"] t | none
  guard (0 < e && e ≤ 8)
  let (nextItem,t) ← IteratorMapped.declaration t
  guard (distinct [iter,items,item,param,nextItem])
  let t ← consume [.word iter,.dot,.word "next",.lp,.rp,.semi,
    .word items,.dot,.word "push",.lp,.word item,.comma,.word nextItem,.dot,
    .word "value",.rp,.semi,.rc] t
  let (a,t) ← assertion items 0 t
  let (b,t) ← assertion items 1 t
  let (c,t) ← assertion items 2 t
  let (d,[]) ← assertion items 3 t | none
  return ⟨⟨x,y,z,e⟩,[a,b,c,d]⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (asi ts)

end JsProof.Test262.IteratorPower
