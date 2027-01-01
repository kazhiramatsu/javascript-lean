namespace Case0

def header := include_str "Case0.header"

GROUP_DEFINITIONS
def body := GROUP_BODY
def program : BinaryScript.Program := GROUP_PROGRAM
def raw := header ++ body

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
GROUP_CHECKS

theorem assembled : BinaryScript.Sequence.Complete false (some a0.first) body program :=
  GROUP_CHAIN

theorem sloppy : BinaryScript.check false program = true := by kernel_rfl
theorem strict : BinaryScript.check true program = true := by kernel_rfl

theorem proved : ∀ mode, BinaryScript.Pass mode (script mode raw) :=
  BinaryScript.Sequence.pass bind comment assembled sloppy strict

theorem composed : ∀ mode, BinaryComposition.Pass mode (script mode raw) :=
  BinaryComposition.promote proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
