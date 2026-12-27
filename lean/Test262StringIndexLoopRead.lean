import Test262StringIndexLoopTerms
import Test262StringLiteralScan

/-! Whole Script reader for nested guard and counted search loop.
Restrict the syntax to consecutive, non-wrapping UTF-16 values with
at least one iteration and a nonempty in-range query. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000

namespace JsProof.Test262.StringIndexLoop
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)

def header (subject : String) : Reader (Names × Nat × Nat)
  | .word "for" :: .lp :: .word "var" :: .word offset :: .gt :: .decimal 0 :: .comma ::
    .word code :: .gt :: .decimal low :: .semi :: .word i :: .logical .coalesce ::
    .decimal high :: .semi :: .word j :: .question :: .comma :: .word k :: .question ::
    .rp :: .lc :: tail => do
    guard (Realm.scriptIdentifier offset && Realm.scriptIdentifier code)
    guard (offset ≠ subject ∧ code ≠ subject ∧ code ≠ offset)
    guard (i = code ∧ j = code ∧ k = offset)
    return ((⟨subject,offset,code⟩,low,high),tail)
  | _ => none

def program : Tokens → Option Program
  | .word "var" :: .word obj :: .gt :: .word "new" :: .word "String" :: .lp ::
    .text subject :: .rp :: .semi :: xs => do
    guard (Realm.scriptIdentifier obj)
    let ((ns,low,high),.word "if" :: .lp :: tail) ← header obj xs | none
    let ((width,start),.equal true true :: more) ← call ns tail | none
    let (miss,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: msg) ← comparison ns more | none
    diagnostic ns msg.length msg
    let p : Program := ⟨subject,low,high,width,start,miss⟩
    guard (Valid p)
    return p
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map (·.kind))

end JsProof.Test262.StringIndexLoop
