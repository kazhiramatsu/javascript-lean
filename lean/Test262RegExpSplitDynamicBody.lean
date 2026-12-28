import Test262RegExpSplitDynamicTerms

/-! The exec body can increment a captured counter or write its own
cursor directly. A captured receiver name must be the splitter that
owns the function. Normal fall-through returns undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpSplitDynamic.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)
open RegExpClosures (Base Action)
open RegExpClosures.Parser (raises)

def command (s : Scope) (owner : Option String) : Reader Action
  | .word name :: .word "+=" :: .decimal 1 :: .semi :: xs => do
    guard (s.variables.contains name)
    return (.bump name,xs)
  | .word name :: .dot :: .word "lastIndex" :: .gt :: xs => do
    let base ← if name = "this" then some Base.self
      else if owner = some name then some (Base.named name) else none
    let (d,.semi :: tail) ← literal xs | none
    return (.store base Objects.RegExpExec.lastKey (.datum d),tail)
  | _ => none

def body (s : Scope) (owner : Option String) (rev : List Action) : Nat → Reader Body
  | _,.rc :: xs => some (⟨rev.reverse,.value (.datum .undef)⟩,xs)
  | _,.word "return" :: xs => do
    let (v,tail) ← result s xs
    return (⟨rev.reverse,v⟩,← blockEnd tail)
  | _,.word "throw" :: xs => do
    return (⟨rev.reverse,.raise⟩,← raises (.word "throw" :: xs))
  | k+1,ts => do
    let (a,tail) ← command s owner ts
    body s owner (a :: rev) k tail
  | _,_ => none

def execBody (s : Scope) (owner : Option String) : Reader Body
  | .word "function" :: .lp :: .rp :: .lc :: xs => body s owner [] 16 xs
  | _ => none

end JsProof.Test262.RegExpSplitDynamic.Parser
