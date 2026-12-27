import Test262TemporalInvalidRead

/-!
An offset loop visits the dense literal once, in order. Retain the
offset argument of each invocation. Resolve both calls of a compare callback independently. Preserve the
actual operand order, even if a diagnostic describes a different order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Objects.Temporal Values
open TemporalLex (take family string Reader)
open Read

def offsets : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (m,t) ← string ts
    if let some t := take [.rb] t then return ([m],t)
    let (ms,t) ← offsets n (← take [.comma] t)
    return (m::ms,t)

def loop (s : Site) (pairs : Bool) (ts : Tokens) : Option (List Attempt × Tokens) := do
  guard (pairs ∧ s.family = .zonedDateTime ∧ s.op = .fromString)
  let (ms,t) ← offsets 16 (← take [.word "for",.lp,.word "const",.word "offset",.word "of",.lb] ts)
  let (block,t) ← beginAssert (← take [.rp,.lc] t)
  let (f,t) ← family t
  guard (f = s.family)
  let t ← take [.dot,.word "from",.lp,.word "arg",.comma,.lc,.word "offset",.rc,.rp] t
  let t ← endAssert block 3 t
  return (ms.map Attempt.offset,← take [.rc] t)

def parse (ts : Tokens) : Option Program := do
  let (b,early,xs,t) ← setup ts
  let (pairs,t) ← callback t
  let scope := if pairs then 2 else 1
  let (block,t) ← beginAssert t
  let (s,a,t) ← site b t
  let t ← endAssert block scope t
  let (more,t) ← match a with
    | .compare _ _ => do
      let (block,t) ← beginAssert t
      let (f,t) ← family t
      guard (f = s.family)
      let (.compare next x,t) ← Read.compare b (← take [.dot,.word "compare",.lp] t) | none
      pure ([Attempt.compare next x],← endAssert block scope t)
    | .direct => loop s pairs t <|> some ([],t)
    | _ => some ([],t)
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨s,b,early,pairs,xs,a::more⟩

end JsProof.Test262.TemporalInvalid
