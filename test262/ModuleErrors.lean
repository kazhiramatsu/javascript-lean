namespace Case0

def source := include_str "Case0.raw"

theorem detected : Negative.ModuleErrors.rejects source = true := by kernel_rfl

theorem «module» : Negative.ModuleErrors.SyntaxError source :=
  Negative.ModuleErrors.rejects_sound detected

theorem moduleStop : JsProof.Flow.Early.NoEntry (Negative.ModuleErrors.SyntaxError source)
    (Negative.ModuleErrors.rejects source) :=
  JsProof.Flow.Early.noEntry detected «module»

end Case0
#print axioms Case0.module
#print axioms Case0.moduleStop
#eval echo Case0.source
