namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.TemporalLex.Tokens × AnnexDateThrow.Program := annexDateThrowSnapshot% "Case0.body"
def tokens := proposal.1
def program := proposal.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AnnexDateThrow.lexAll body = .ok tokens := by kernel_rfl
theorem parse : AnnexDateThrow.parse tokens = some program := by kernel_rfl
theorem evaluated : AnnexDateThrow.check program = true := by kernel_rfl
theorem proved : ∀ strict, AnnexDateThrow.Pass strict (script strict raw) :=
  fun strict => AnnexDateThrow.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
