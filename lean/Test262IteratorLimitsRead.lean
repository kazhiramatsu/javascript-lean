import Test262IteratorLimitsLex

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorLimits
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)
open IteratorPlan (Apply Method)

def items (it : String) : Nat → Reader (List Apply)
  | _,.rb :: .semi :: tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← IteratorLazy.param ts
    guard (x != it)
    let .word name :: t ← consume [.word it,.dot] t | none
    guard (name == "take" || name == "drop")
    let a : Apply := ⟨← Method.ofName name,.noArgs⟩
    let t ← consume [.lp,.word x,.rp] t
    if let .rb :: .semi :: tail := t then return ([a],tail)
    let (as,tail) ← items it n (← consume [.comma] t)
    return (a::as,tail)

def optionalHook : Reader (Option String)
  | .word "const" :: .word obj :: .eq :: ts => do
    let t ← consume [.lc,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.lp,.rp,.lc,
      .word "return",.lc,.rc,.semi,.rc,.rc,.semi] ts
    return (some obj,t)
  | ts => some (none,ts)

def trials (hook : Option String) (fn : String) : Nat → Input → Option (List Trial)
  | _,[.rc] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← statement hook fn ts
    return q :: (← trials hook fn n t)

def decode : Input → Option Program
  | .word "const" :: .word it :: .eq :: ts => do
    let .word array :: .eq :: .lb :: ts ← consume [.lb,.rb,.dot,.word "values",.lp,.rp,.semi,
      .word "const"] ts | none
    let (a::as,t) ← items it 8 ts | none
    let (obj,t) ← optionalHook t
    let (fn,t) ← IteratorLazy.outer (it::obj.toList) array t
    let q::qs ← trials obj fn 16 t | none
    return ⟨obj.isSome,a::as,q::qs⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorLimits
