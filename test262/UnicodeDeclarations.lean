namespace Case0
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Unicode.Proposal := unicodeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem trivia : headerOK header = true := by kernel_rfl
theorem expanded : body = proposal.text := by kernel_rfl
theorem valid : proposal.ok = true := by kernel_rfl
theorem proved : ∀ strict, Unicode.Pass strict (script strict raw) :=
  Unicode.pass bind trivia expanded valid
end Case0
#print axioms Case0.proved
#eval echo Case0.raw
