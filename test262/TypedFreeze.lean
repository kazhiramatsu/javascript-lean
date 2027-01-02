namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Lex.Tokens × TypedFreeze.Program := typedFreezeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedFreeze.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedFreeze.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : TypedFreeze.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedFreeze.Pass strict (script strict raw) :=
  TypedFreeze.pass bind comment lex parse accepted

theorem composed : ∀ strict, TypedFreezeComposition.Pass strict (script strict raw) :=
  fun mode => TypedFreezeComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
