namespace Case0

def source := include_str "Case0.raw"

theorem detected : Negative.ModuleErrors.rejects source = true := by kernel_rfl

theorem «module» : Negative.ModuleErrors.SyntaxError source :=
  Negative.ModuleErrors.rejects_sound detected

theorem moduleStop : Early.NoEntry (Negative.ModuleErrors.SyntaxError source)
    (Negative.ModuleErrors.rejects source) :=
  Early.noEntry detected «module»

end Case0
#print axioms Case0.module
#print axioms Case0.moduleStop
#eval echo Case0.source
