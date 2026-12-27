namespace Case0

def source := include_str "Case0.raw"

theorem raw : Negative.RawErrors.SyntaxError source :=
  Negative.RawErrors.rejects_sound (by kernel_rfl)

end Case0
#print axioms Case0.raw
#eval echo Case0.source
