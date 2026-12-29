import Test262IteratorAdaptLex
import Test262IteratorClosureTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorAdapt
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool lines)
open PrototypeGlobals (finish)
open IteratorEager (assertion)

def identityCheck (x : String) (ts : Input) := do
  finish (← consume [.word x,.comma,.word "Iterator",.dot,.word "from",.lp,.word x,.rp]
    (← assertion ts))

def identityChecks (spec : ClassSpec) (cls it : String) (ts : Input) : Option Program := do
  let .word "const" :: .word a :: .eq :: .lb :: t ← identityCheck it ts | none
  guard (distinct [cls,it,a])
  let (xs,t) ← IteratorEager.arrayItems 12 t
  let t ← consume [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.semi] t
  let [] ← identityCheck a t | none
  return .identity spec xs

def compare (x : String) (ts : Input) : Option ((Test × Bool) × Input) := do
  let t ← assertion ts
  let (mode,tail) ← match t with
    | .word "Symbol" :: .dot :: .word "iterator" :: .word "in" :: .word y :: rest => do
      guard (x == y)
      some (Test.iterable,rest)
    | .word y :: .word "instanceof" :: .word "Iterator" :: rest => do
      guard (x == y)
      some (Test.instanceOf,rest)
    | _ => none
  let .comma :: .word b :: tail := tail | none
  return ((mode,← bool b),← finish tail)

def contrast (spec : ClassSpec) (cls it : String) (ts : Input) : Option Program := do
  let ((mode,before),t) ← compare it ts
  let .word "const" :: .word w :: .eq :: t := t | none
  guard (distinct [cls,it,w])
  let t ← consume [.word "Iterator",.dot,.word "from",.lp,.word it,.rp,.semi] t
  let .word b :: tail ← consume [.word it,.word "!==",.word w,.comma] (← assertion t) | none
  let ((again,after),[]) ← compare w (← finish tail) | none
  let sameTest : Bool := match mode,again with
    | .iterable,.iterable | .instanceOf,.instanceOf => true
    | _,_ => false
  guard sameTest
  return .wrapper spec ⟨mode,before,← bool b,after⟩

def decode : Input → Option Program
  | .word "class" :: ts => do
    let ((spec,cls),t) ← declaration (.word "class" :: ts)
    let (it,t) ← IteratorClosure.declareIterator cls [] t
    identityChecks spec cls it t <|> contrast spec cls it t
  | ts => do
    let q :: qs ← invalidList 12 ts | none
    return .invalid (q :: qs)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorAdapt
