namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : NumberRadix.Poison.Tokens × NumberRadix.Poison.Program := radixPoisonSnapshot% "Case0.body"
def tokens := proposal.1
def program := proposal.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : NumberRadix.Poison.lexAll body = .ok tokens := by kernel_rfl
theorem parse : NumberRadix.Poison.parse tokens = some program := by kernel_rfl
theorem evaluated : NumberRadix.Poison.check program = true := by kernel_rfl
theorem proved : ∀ strict, NumberRadix.Poison.Pass strict (script strict raw) :=
  NumberRadix.Poison.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, RadixFile.Abrupt strict (script strict raw) ∧
    RadixFile.AbruptSource strict (script strict raw) :=
  fun strict => ⟨RadixFile.poison.mp (proved strict),
    RadixFile.poison_source (lexedWith _ bind comment lex strict) parse evaluated⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
