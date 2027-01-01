namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedCallbackThis.Tokens × TypedCallbackThis.Program :=
  typedCallbackThisStrictSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedCallbackThis.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedCallbackThis.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedCallbackThis.verify true proposal.2 = true := by kernel_rfl
theorem proved : TypedCallbackThis.Pass true (script true raw) :=
  TypedCallbackThis.passOne bind comment lex parse evaluated

theorem composed : TypedCallbackThisComposition.Pass true (script true raw) :=
  TypedCallbackThisComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
