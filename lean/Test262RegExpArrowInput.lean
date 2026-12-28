import Test262RegExpArrowBlock

/-! Check the two complete constructor sites, method calls, successful
return assertions and the intermediate count. Distinct lexical names
prevent temporal-dead-zone reads through a later declaration. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow.Parser
open TypedArrayBrands (Tokens Reader)

structure Locals where
  source : String
  alternate : String
  flags : String
  count : String

def Locals.used (x : Locals) := [x.source,x.alternate,x.flags,x.count]

def creation (names : Locals) (pattern : String) : Reader String
  | .word "let" :: .word name :: .gt :: .word "new" :: .word "RegExp" :: .lp ::
      .word p :: .comma :: .word f :: .rp :: .semi :: tail => do
    guard (fresh names.used name && decide (p = pattern ∧ f = names.flags))
    return (name,tail)
  | _ => none

def first (names : Locals) (rx : String) : Reader (String × Case × Nat)
  | .word "let" :: .word variableName :: .gt :: ts => do
    guard (fresh (rx :: names.used) variableName)
    let ((s,a),.semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text output ::
        .comma :: .word resultName :: .rp :: .semi :: .word "assert" :: .dot ::
        .word "sameValue" :: .lp :: .word n :: .comma :: .decimal total :: .rp ::
        .semi :: tail) ← call names.count rx ts | none
    guard (variableName = resultName ∧ n = names.count ∧ total ≤ 65536)
    return ((variableName,⟨s,a,output⟩,total),tail)
  | _ => none

def second (count rx : String) : Tokens → Option Case
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text output :: .comma :: ts => do
    let ((s,a),[.rp,.semi,.rc]) ← call count rx ts | none
    return ⟨s,a,output⟩
  | _ => none

def block (names : Locals) (alternate : Values.Text) (ts : Tokens) : Option Block := do
  let (rx,tail) ← creation names names.source ts
  let ((res,a,n),ts) ← first names rx tail
  let (other,tail) ← creation names names.alternate ts
  guard (other ≠ rx ∧ other ≠ res)
  return ⟨names.count,a,n,alternate,← second names.count other tail⟩

def script : Tokens → Option Program
  | .word "let" :: .word source :: .gt :: .text s :: .semi :: .word "let" :: .word alternate ::
      .gt :: .text a :: .semi :: .word "for" :: .lp :: .word "let" :: .word flags ::
      .word "of" :: .lb :: ts => do
    guard (fresh [] source && fresh [source] alternate && fresh [source,alternate] flags)
    let (fs,.rp :: .lc :: .word "let" :: .word n :: .gt ::
        .decimal 0 :: .semi :: tail) ← RegExpTemplate.Parser.flags ts.length ts | none
    guard (fresh [source,alternate,flags] n)
    return ⟨s,fs,← block ⟨source,alternate,flags,n⟩ a tail⟩
  | _ => none

end JsProof.Test262.RegExpArrow.Parser
