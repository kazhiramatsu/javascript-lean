import Test262IteratorArrayResultRun

/-! Closed scripts. The optional comparison references only the output
array, the separate expected array, the loop variable and its local
shift result. Shared globals cannot be shadowed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorArrayResult
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open IteratorEager (literal arrayItems)

abbrev lexAll := IteratorAdapt.lexAll

def names (xs : List String) := distinct xs && !xs.contains "assert" && !xs.contains "Array"

def isArray (receiver : String) : Reader Bool := fun ts => do
  let .word b :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "Array",
    .dot,.word "isArray",.lp,.word receiver,.rp,.comma] ts | none
  return (← bool b,← finish t)

def compareTail (i a : String) (ts : Input) : Option (Option (List Nat)) := do
  if ts.isEmpty then return none
  let .word x :: .eq :: .lb :: t ← consume [.word "const"] ts | none
  let (xs,t) ← arrayItems 12 t
  let .word y :: t ← consume [.semi,.word "for",.lp,.word "const"] t | none
  let .word z :: t ← consume [.word "of",.word a,.rp,.lc,.word "const"] t | none
  guard (names [i,a,x,y,z])
  let t ← consume [.eq,.word x,.dot,.word "shift",.lp,.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word y,.comma,.word z] t
  let [.rc] ← finish t | none
  return some xs

def decode (ts : Input) : Option Program := do
  let .word i :: .eq :: t ← consume [.word "const"] ts | none
  let (input,.semi :: t) ← literal t | none
  let (before,t) ← match t with
    | .word "assert" :: _ => do
      let (before,t) ← isArray i t
      pure (some before,t)
    | _ => some (none,t)
  let .word a :: t ← consume [.word "const"] t | none
  guard (names [i,a])
  let t ← consume [.eq,.word i,.dot,.word "toArray",.lp,.rp,.semi] t
  let (after,t) ← isArray a t
  let .number n :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word a,
    .dot,.word "length",.comma] t | none
  return ⟨input,before,after,n,← compareTail i a (← finish t)⟩

def parse (ts : Tokens) := decode (ts.map Runtime.Token.lexeme)

theorem comparison_empty (i a : String) : compareTail i a [] = some none := by rfl

end JsProof.Test262.IteratorArrayResult
