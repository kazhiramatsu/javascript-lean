import Test262HarnessRosterCalls

/-!
A closed histogram callback and its caller. Resolve each concrete intrinsic separately. Entries marked none represent the conditional Float16Array slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessRoster
open Objects TypedArrays
open TypedArrayFamily (Family Features Factory address projection)
open TypedArrayBrands (abstractId)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def special : List Char → Option (String × List Char)
  | '!'::'='::'='::xs => some ("#neq",xs)
  | '|'::'|'::xs => some ("#or",xs)
  | '?'::xs => some ("#cond",xs)
  | '<'::xs => some ("#lt",xs)
  | '>'::xs => some ("#gt",xs)
  | '/'::'/'::_ | '/'::'*'::_ => none
  | '/'::xs => some ("#div",xs)
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if let some (op,xs) := special (c::cs) then
      return ⟨.word op,line⟩ :: (← scan fuel false xs)
    let (part,xs) ← JsProof.Test262.Runtime.Lex.read false line c cs
    let ts ← scan fuel part.after xs
    pure (part.emit line ts)

def lex (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported roster operator"
  pure ts

structure Program where
  entries : List (Option Element)
  start : Nat
  count : Nat
  deriving Repr, Lean.ToExpr

def choose (half : Bool) : Option Element → Option Element
  | some e => some e
  | none => if half then some .float16 else none

def expected (half : Bool) (p : Program) :=
  let a := p.entries.map (choose half)
  if half then a else a.take p.start ++ a.drop (p.start+p.count)

def compare (half : Bool) (p : Program) :=
  decide (expected half p = (numeric half).map some)

def approved (p : Program) := compare false p && compare true p

namespace Decode
def constructorName (name : String) : List Element → Option Element
  | [] => none
  | c::more => if c.name = name then some c else constructorName name more

def entry : Tokens → Option (Option Element × Tokens)
  | ⟨.word "hasFloat16Array",_⟩::t => do
    pure (none,← take [.word "#cond",.word "Float16Array",.colon,.word "undefined"] t)
  | ⟨.word n,_⟩::t => do pure (some (← constructorName n (numeric false)),t)
  | _ => none

def entries : Nat → Tokens → Option (List (Option Element) × Tokens)
  | 0,_ => none
  | n+1,t => do
    let (e,t) ← entry t
    if let some t := take [.comma] t then
      let (xs,t) ← entries n t
      return (e::xs,t)
    pure ([e],← take [.rb] t)

def start := take [.word "assert",.lp,.word "typeof",.word "TypedArray",.same,.str (ascii "function"),
  .rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "TypedArray",.comma,
  .word "Object",.dot,.word "getPrototypeOf",.lp,.word "Uint8Array",.rp,.rp,.semi,
  .word "var",.word "hasFloat16Array",.eq,.word "typeof",.word "Float16Array",.word "#neq",
  .str (ascii "undefined"),.semi,.word "var",.word "expectCtors",.eq,.lb]

def callback := take [.rp,.semi,.word "var",.word "callCounts",.eq,.lc,.rc,.semi,.word "var",
  .word "totalCallCount",.eq,.number 0,.semi,.word "testWithTypedArrayConstructors",.lp,
  .word "function",.lp,.word "TA",.comma,.word "makeCtorArg",.rp,.lc,.word "var",.word "name",
  .eq,.word "TA",.dot,.word "name",.semi,.word "callCounts",.lb,.word "name",.rb,.eq,.lp,
  .word "callCounts",.lb,.word "name",.rb,.word "#or",.number 0,.rp,.plus,.number 1,.semi,
  .word "totalCallCount"]

def loop := take [.rp,.semi,.word "var",.word "expectEachCallCount",.eq,.word "totalCallCount",
  .word "#div",.word "typedArrayConstructors",.dot,.word "length",.semi,.word "for",.lp,
  .word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "#lt",.word "typedArrayConstructors",
  .dot,.word "length",.semi,.word "i"]
end Decode

def parse (t : Tokens) : Option Program := do
  let (entries,t) ← Decode.entries 12 (← Decode.start t)
  let (start,t) ← numberToken (← take [.semi,.word "if",.lp,.bang,.word "hasFloat16Array",.rp,
    .word "expectCtors",.dot,.word "splice",.lp] t)
  let (count,t) ← numberToken (← take [.comma] t)
  guard (start < 100 ∧ count < 100)
  let (_,t) ← textToken (← take [.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,
    .word "typedArrayConstructors",.comma,.word "expectCtors",.comma] t)
  let t ← tight (← Decode.callback t)
  let (_,t) ← textToken (← take [.increment,.semi,.rc,.rp,.semi,.word "assert",.lp,
    .word "totalCallCount",.word "#gt",.word "typedArrayConstructors",.dot,.word "length",.comma] t)
  let t ← tight (← Decode.loop t)
  let (_,t) ← textToken (← take [.increment,.rp,.lc,.word "var",.word "name",.eq,
    .word "typedArrayConstructors",.lb,.word "i",.rb,.dot,.word "name",.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "callCounts",.lb,.word "name",.rb,
    .comma,.word "expectEachCallCount",.comma,.word "name",.plus] t)
  let [] ← take [.rp,.semi,.rc] t | none
  pure ⟨entries,start,count⟩

end JsProof.Test262.HarnessRoster
