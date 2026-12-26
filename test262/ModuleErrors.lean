namespace Case0

def source := include_str "Case0.raw"

theorem «module» : Negative.ModuleErrors.SyntaxError source :=
  Negative.ModuleErrors.rejects_sound (by kernel_rfl)

end Case0
#print axioms Case0.module
#eval echo Case0.source
