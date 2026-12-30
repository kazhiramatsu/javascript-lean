namespace Case0

def aux := include_str "tcoHelper.js"
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TailPosition.Program :=
  tailPosition% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TailPosition.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TailPosition.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TailPosition.succeeds true proposal.2 = true := by kernel_rfl
theorem harness : TemplateTail.helper aux = some TemplateTail.count := by kernel_rfl
theorem proved : TailPosition.Pass true aux (script true raw) :=
  TailPosition.pass bind comment lex parse evaluated harness

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
