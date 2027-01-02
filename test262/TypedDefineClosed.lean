namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedDefine.Tokens × TypedDefine.Program :=
  typedDefineClosedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedDefine.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedDefine.parse .closed proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedDefine.verify .closed proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedDefine.Pass .closed strict (script strict raw) :=
  TypedDefine.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedDefineComposition.Pass .closed strict (script strict raw) :=
  fun mode => TypedDefineComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
