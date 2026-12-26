namespace Case0

def source := include_str "Case0.raw"

theorem sloppy : Runtime.Throws .sloppy source .EXPECTED := Runtime.sound (by kernel_rfl)
theorem strict : Runtime.Throws .strict source .EXPECTED := Runtime.sound (by kernel_rfl)
theorem raw : Runtime.Throws .raw source .EXPECTED := Runtime.sound (by kernel_rfl)

end Case0
#print axioms Case0.sloppy
#print axioms Case0.strict
#print axioms Case0.raw
#eval echo Case0.source
