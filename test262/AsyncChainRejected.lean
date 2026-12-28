namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ChainRejection.Program :=
  asyncChainRejected% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ChainRejection.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ChainRejection.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ChainRejection.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, ChainRejection.Diagnostic strict (script strict raw) :=
  ChainRejection.diagnostic bind comment lex parse evaluated

theorem reactions : ∀ strict, ∃ ts p,
    LexedWith ChainRejection.lex strict (script strict raw) ts ∧
    ChainRejection.Read.script ts = some (p,[]) ∧ ChainRejection.Witness p := by
  intro strict
  obtain ⟨ts,p,tokens,read,_,observed⟩ := diagnostic strict
  exact ⟨ts,p,tokens,read,observed⟩

end Case0
#print axioms Case0.diagnostic
#print axioms Case0.reactions
#eval echo Case0.raw
