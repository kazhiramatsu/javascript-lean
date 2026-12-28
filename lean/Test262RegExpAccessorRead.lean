import Test262RegExpAccessorTerms

/-! A marker write must precede every assertion. The function
call enters the constructor getter, while new may enter only the
source or flags path. The descriptor list determines availability,
and the actual descriptor lookup determines evaluation order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAccessor
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open Objects.RegExpDispatch (Mode)
open BigIntMethod.Parser (blockEnd close)
open RegExpFlagError.Parser (expected)
open RegExpMark.Parser (statement)
open RegExpRelation.Parser (positive)

def mode : Reader Mode
  | .word "new" :: ts => some (.construct,ts)
  | ts => some (.call,ts)

def available (ds : List Definition) : Mode → Bool
  | .call => ds.any fun d => decide (d.site = .ctor)
  | .construct => ds.any fun d => decide (d.site ≠ .ctor)

def assertion (ns : Names) (ds : List Definition) (ts : Tokens) :
    Option (Probe × Tokens) := do
  let (⟨.marker,rhs⟩,ts) ← statement ns.object ts | none
  guard (positive rhs)
  let (target,ts) ← expected ns.error ts
  let (m,.word "RegExp" :: .lp :: .word arg :: .rp :: ts) ← mode ts | none
  guard (arg = ns.object && available ds m)
  return (⟨rhs,m,target⟩,← close none (← blockEnd ts))

def rows (ns : Names) (ds : List Definition) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | k+1,ts => do
    let (p,tail) ← assertion ns ds ts
    return p :: (← rows ns ds k tail)
  | _,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((ns,ds),rest) ← Parser.setup (RegExpMark.Parser.kinds false ts)
  guard (!rest.isEmpty)
  return ⟨ds,← Parser.rows ns ds rest.length rest⟩

end JsProof.Test262.RegExpAccessor
