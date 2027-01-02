namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ObjectLocale.Tokens × ObjectLocale.Program :=
  objectLocaleSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ObjectLocale.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ObjectLocale.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check false true = true := by kernel_rfl
theorem proved : ObjectLocale.Pass false true (script true raw) :=
  ObjectLocale.pass bind comment lex parse evaluated

theorem composed : ObjectLocaleComposition.Pass false true (script true raw) :=
  ObjectLocaleComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
