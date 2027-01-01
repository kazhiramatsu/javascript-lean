namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassPrivateMembers.Tokens × ClassPrivateMembers.Program :=
  classPrivateMembersSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassPrivateMembers.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassPrivateMembers.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, ClassPrivateMembers.Pass strict (script strict raw) :=
  ClassPrivateMembers.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, ClassPrivateMembers.MemberFlow.Pass strict (script strict raw) :=
  fun mode => ClassPrivateMembers.MemberFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
