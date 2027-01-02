namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : GeneratorFormal.Tokens × GeneratorFormal.Program :=
  generatorFormalSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GeneratorFormal.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : GeneratorFormal.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GeneratorFormal.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, GeneratorFormal.Pass strict (script strict raw) :=
  GeneratorFormal.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, Accepted GeneratorParameter.sys GeneratorParameter.initial
    GeneratorFormal.lexAll GeneratorFormal.parse strict (script strict raw) GeneratorParameter.Completed :=
  fun strict => GeneratorParameter.file.mpr (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
