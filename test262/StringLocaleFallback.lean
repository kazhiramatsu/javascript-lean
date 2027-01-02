namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringLocaleFallback.Program × Nat × Nat := stringLocaleFallbackSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : StringLiteralScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    StringLiteralScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : StringLiteralScan.first proposal.1 = proposal.2.2.1 :=
  StringLiteralScan.first_width width start
theorem right : StringLiteralScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  StringLiteralScan.second_offset width suffix continuation
theorem joined : StringLiteralScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : StringLiteralScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  StringLiteralScan.lex_stages splitText left right joined
theorem parse : StringLocaleFallback.parse tokens = some program := by kernel_rfl
theorem evaluated : StringLocaleFallback.check program = true := by kernel_rfl
theorem proved : ∀ strict, StringLocaleFallback.Pass strict (script strict raw) :=
  fun strict => StringLocaleFallback.pass_cut (strict := strict) bind comment lex parse evaluated

theorem composed : ∀ strict, StringLocaleFallback.FallbackFlow.Pass strict (script strict raw) :=
  fun mode => StringLocaleFallback.FallbackFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
