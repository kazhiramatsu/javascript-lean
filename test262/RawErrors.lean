namespace Case0

def source := include_str "Case0.raw"

theorem detected : Negative.RawErrors.rejects source = true := by kernel_rfl

theorem raw : Negative.RawErrors.SyntaxError source :=
  Negative.RawErrors.rejects_sound detected

theorem rawStop : JsProof.Flow.Early.NoEntry (Negative.RawErrors.SyntaxError source)
    (Negative.RawErrors.rejects source) :=
  JsProof.Flow.Early.noEntry detected raw

end Case0
#print axioms Case0.raw
#print axioms Case0.rawStop
#eval echo Case0.source
