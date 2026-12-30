namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Values.Source.Tokens × AnnexAlias.Program := annexAliasSnapshot% "Case0.body"
def tokens := proposal.1
def program := proposal.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AnnexAlias.lexAll body = .ok tokens := by kernel_rfl
theorem parse : AnnexAlias.parse tokens = some program := by kernel_rfl
theorem evaluated : AnnexAlias.check program = true := by kernel_rfl
theorem proved : ∀ strict, AnnexAlias.Pass strict (script strict raw) :=
  fun strict => AnnexAlias.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
