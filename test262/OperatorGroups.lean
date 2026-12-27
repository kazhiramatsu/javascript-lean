namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"

GROUP_DEFINITIONS
def body := GROUP_BODY

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
GROUP_CHECKS

theorem assembled : BinaryScript.Block.Complete false (some a0.first) body :=
  GROUP_CHAIN

theorem proved : ∀ strict, BinaryScript.Pass strict (script strict raw) :=
  BinaryScript.Block.pass bind comment assembled

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
