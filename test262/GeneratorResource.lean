namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : GeneratorResource.Tokens × GeneratorResource.Program :=
  generatorResourceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GeneratorResource.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : GeneratorResource.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GeneratorResource.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, GeneratorResource.Pass false strict (script strict raw) :=
  GeneratorResource.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w GeneratorResource.lexAll GeneratorResource.parse strict (script strict raw)
      (fun p => p.asynchronous = false ∧ ∃ m, p.mode = some m ∧ GeneratorRelease.Seen w p m) :=
  fun strict _ _ _ sys w =>
    (GeneratorRelease.file (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
