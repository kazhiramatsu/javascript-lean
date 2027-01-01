namespace Case0

def header := include_str "Case0.header"

GROUP_DEFINITIONS
def body := GROUP_BODY
-- Echo the very term in the theorem. The controller compares it with
-- the pinned original, just as in UnicodeDeclarations and PropertyEscapes.
def raw := header ++ body

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
GROUP_CHECKS

theorem assembled : BinaryScript.Block.Complete false (some a0.first) body :=
  GROUP_CHAIN

theorem proved : ∀ strict, BinaryScript.Pass strict (script strict raw) :=
  BinaryScript.Block.pass bind comment assembled

theorem composed : ∀ strict, BinaryComposition.Pass strict (script strict raw) :=
  BinaryComposition.promote proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
