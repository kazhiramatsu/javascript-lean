import Test262RegExpShadowTerms

/-! The custom exec has exactly one unused parameter and a local
array returned after the optional groups setup. The derived class has
no other elements. The alternative literal route admits no subclass. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShadow.Parser
open TypedArrayBrands (Tokens Reader)

def overrideBody (name : String) : Reader Override
  | .word "exec" :: .lp :: .word param :: .rp :: .lc ::
      .word "const" :: .word result :: .gt :: .lb :: rest => do
    guard (fresh [name] param && fresh [name,param] result)
    let (entries,.semi :: .word target :: .dot :: .word "index" :: .gt :: .decimal n ::
        .semi :: tail) ← RegExpTemplate.Parser.flags rest.length rest | none
    guard (target = result ∧ n ≤ 65536)
    let (groups,ts) ← match tail with
      | .word "return" :: _ => some (none,tail)
      | _ => do
        let (desc,more) ← set (some result) tail
        some (some desc,more)
    let .word "return" :: .word v :: .semi :: .rc :: ts := ts | none
    guard (v = result)
    return (⟨entries,n,groups⟩,ts)
  | _ => none

structure Bindings where
  source : Source
  used : List String
  rx : String

def source : Reader Bindings
  | .word "const" :: .word rx :: .gt :: .word raw :: .semi :: rest => do
    guard (fresh [] rx)
    return (⟨.literal (← RegExpAlternative.literal raw),[rx],rx⟩,rest)
  | .word "class" :: .word n :: .word "extends" :: .word "RegExp" :: .lc :: ts => do
    guard (fresh [] n)
    let (body,.rc :: .semi :: .word "const" :: .word rx :: .gt ::
        .word "new" :: .word target :: .lp :: .rp :: .semi :: tail) ← overrideBody n ts | none
    guard (fresh [n] rx && decide (target = n))
    return (⟨.derived body,[rx,n],rx⟩,tail)
  | _ => none

def init (b : Bindings) : Reader (String × Values.Text)
  | .word "const" :: .word result :: .gt :: .word v :: .dot :: .word "exec" ::
      .lp :: .text subject :: .rp :: .semi :: tail => do
    guard (fresh b.used result && decide (v = b.rx))
    return ((result,subject),tail)
  | _ => none

end JsProof.Test262.RegExpShadow.Parser
