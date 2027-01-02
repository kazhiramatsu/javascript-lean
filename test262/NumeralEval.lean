namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Numeral.Tokens × Numeral.Direct.Writes :=
  earlyNumeralSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Numeral.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Numeral.Direct.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Numeral.Direct.check proposal.2 = true := by kernel_rfl
theorem proved : Numeral.Direct.Pass (script true raw) :=
  Numeral.Direct.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : NumeralRuntime.Eval (script true raw) :=
  NumeralRuntime.direct_file.mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
