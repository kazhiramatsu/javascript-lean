namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × LiteralProto.Program :=
  literalProto% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : LiteralProto.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : LiteralProto.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : LiteralProto.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, LiteralProto.Pass strict (script strict raw) :=
  LiteralProto.pass_both bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
