namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : NumberRadix.Alphabet.Tokens × NumberRadix.Alphabet.Program := radixAlphabetSnapshot% "Case0.body"
def tokens := proposal.1
def program := proposal.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : NumberRadix.Alphabet.lexAll body = .ok tokens := by kernel_rfl
theorem parse : NumberRadix.Alphabet.parse tokens = some program := by kernel_rfl
theorem evaluated : NumberRadix.Alphabet.check program = true := by kernel_rfl
theorem proved : ∀ strict, NumberRadix.Alphabet.Pass strict (script strict raw) :=
  NumberRadix.Alphabet.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, RadixFile.AlphabetLoop strict (script strict raw) ∧
    RadixFile.AlphabetLoopSource strict (script strict raw) :=
  fun strict => ⟨RadixFile.alphabet.mp (proved strict),
    RadixFile.alphabet_source (lexedWith _ bind comment lex strict) parse evaluated⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
