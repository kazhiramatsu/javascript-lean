namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorBox.Tokens × IteratorBox.Program :=
  iteratorBoxSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorBox.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorBox.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem regular : proposal.2.check false = true := by kernel_rfl
theorem strictMode : proposal.2.check true = true := by kernel_rfl
theorem evaluated : proposal.2.both = true :=
  Bool.and_eq_true_iff.mpr ⟨regular,strictMode⟩
theorem proved : ∀ strict, IteratorBox.Pass strict (script strict raw) :=
  IteratorBox.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
