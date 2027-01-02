namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : GeneratorArity.Tokens × GeneratorArity.Program :=
  generatorAritySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GeneratorArity.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : GeneratorArity.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GeneratorArity.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, GeneratorArity.Pass false strict (script strict raw) :=
  GeneratorArity.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (dispatch : JsProof.Objects.Calls Classes.Memory),
    Accepted (JsProof.Flow.plain (FunctionMetadataComposition.lower dispatch)) {}
      GeneratorArity.lexAll GeneratorArity.parse strict (script strict raw)
      (GeneratorCount.Completed dispatch false) :=
  fun strict dispatch => (GeneratorCount.file dispatch).mpr (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
