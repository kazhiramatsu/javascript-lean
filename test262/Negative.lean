namespace Case0

def raw := include_str "Case0.raw"

theorem sloppy : Negative.SyntaxError false raw := Negative.rejects_sound (by kernel_rfl)
theorem strict : Negative.SyntaxError true raw := Negative.rejects_sound (by kernel_rfl)

end Case0
#print axioms Case0.sloppy
#print axioms Case0.strict
#eval echo Case0.raw
