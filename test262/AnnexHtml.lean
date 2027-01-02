namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AnnexHtml.Tokens × AnnexHtml.Program := annexHtmlSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AnnexHtml.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AnnexHtml.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AnnexHtml.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AnnexHtml.Pass strict (script strict raw) :=
  AnnexHtml.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, HtmlCall.Source strict (script strict raw) :=
  fun strict => HtmlCall.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
