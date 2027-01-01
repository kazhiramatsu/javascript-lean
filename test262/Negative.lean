namespace Case0

def raw := include_str "Case0.raw"

theorem sloppyHit : Negative.rejects false raw = true := by kernel_rfl
theorem strictHit : Negative.rejects true raw = true := by kernel_rfl

theorem sloppy : Negative.SyntaxError false raw := Negative.rejects_sound sloppyHit
theorem strict : Negative.SyntaxError true raw := Negative.rejects_sound strictHit

theorem sloppyStop : JsProof.Flow.Early.NoEntry (Negative.SyntaxError false raw) (JsProof.Flow.Early.scriptCheck Negative.rejects false raw) := JsProof.Flow.Early.noEntry (JsProof.Flow.Early.detected sloppyHit) sloppy
theorem strictStop : JsProof.Flow.Early.NoEntry (Negative.SyntaxError true raw) (JsProof.Flow.Early.scriptCheck Negative.rejects true raw) := JsProof.Flow.Early.noEntry (JsProof.Flow.Early.detected strictHit) strict

end Case0
#print axioms Case0.sloppy
#print axioms Case0.strict
#print axioms Case0.sloppyStop
#print axioms Case0.strictStop
#eval echo Case0.raw
