namespace Case0

def header := include_str "Case0.header"
def proposal : StringLegacy.Source := stringLegacy% "Case0.body"
def body := proposal.body
def raw := header ++ body

theorem bind : raw = header ++ proposal.body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem active : proposal.items.isEmpty = false := by kernel_rfl
theorem proved : StringLegacy.Pass false (script false raw) :=
  StringLegacy.pass_sloppy proposal bind comment active

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
