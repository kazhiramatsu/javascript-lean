import Test262Edit
import Test262Reflexivity

/-! Direct checks at the proposed source boundary. A malformed proposal
cannot silently delete a statement or hide a restricted line break. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayScan.Cuts

private def accepted (a b body : String) :=
  match lexCut a b body with
  | .ok _ => true
  | _ => false

theorem removed : accepted "x.pop();" "\ny();" "x.pop();\nz();\ny();" = false := by kernel_rfl
theorem changed : accepted "x.pop();" "\ny();" "x.pop();\nx();" = false := by kernel_rfl
theorem fused : (second "var fo" "o = 1;").isSome = false := by kernel_rfl
theorem quote : (first "var x='raw").isSome = false := by kernel_rfl
theorem escaped : (first "var x='\\x32';").isSome = false := by kernel_rfl
theorem lineComment : (first "var x=1;// more").isSome = false := by kernel_rfl
theorem blockComment : (first "var x=1; /*").isSome = false := by kernel_rfl
theorem quotedComment : (first "var x='/*more*/';").isSome = true := by kernel_rfl
theorem quotedOperator : (first "var x='!==';").isSome = true := by kernel_rfl
theorem crossedLF : accepted "return" "\n1;" "return\n1;" = false := by kernel_rfl
theorem crossedCR : accepted "throw" "\re;" "throw\re;" = false := by kernel_rfl
theorem crossedPair : accepted "throw\r" "\ne;" "throw\r\ne;" = false := by kernel_rfl
theorem crossedComment :
    accepted "throw /*" "\n*/e;" "throw /*\n*/e;" = false := by kernel_rfl
theorem unicodeEscape : accepted "x=" "'\\uD800';" "x='\\uD800';" = true := by kernel_rfl
theorem quotedKeyword :
    accepted "var x='return';" "\nx.pop();" "var x='return';\nx.pop();" = true := by kernel_rfl
theorem positions :
    lexCut "x;" "\r\n y;" "x;\r\n y;" = .ok
      [⟨.word "x",0,false⟩,⟨.semi,1,false⟩,⟨.word "y",5,true⟩,⟨.semi,6,false⟩] := by kernel_rfl

end JsProof.Test262.ArrayScan.Cuts

#print axioms JsProof.Test262.ArrayScan.Cuts.removed
#print axioms JsProof.Test262.ArrayScan.Cuts.changed
#print axioms JsProof.Test262.ArrayScan.Cuts.fused
#print axioms JsProof.Test262.ArrayScan.Cuts.quote
#print axioms JsProof.Test262.ArrayScan.Cuts.escaped
#print axioms JsProof.Test262.ArrayScan.Cuts.lineComment
#print axioms JsProof.Test262.ArrayScan.Cuts.blockComment
#print axioms JsProof.Test262.ArrayScan.Cuts.quotedComment
#print axioms JsProof.Test262.ArrayScan.Cuts.quotedOperator
#print axioms JsProof.Test262.ArrayScan.Cuts.crossedLF
#print axioms JsProof.Test262.ArrayScan.Cuts.crossedCR
#print axioms JsProof.Test262.ArrayScan.Cuts.crossedPair
#print axioms JsProof.Test262.ArrayScan.Cuts.crossedComment
#print axioms JsProof.Test262.ArrayScan.Cuts.unicodeEscape
#print axioms JsProof.Test262.ArrayScan.Cuts.quotedKeyword
#print axioms JsProof.Test262.ArrayScan.Cuts.positions
