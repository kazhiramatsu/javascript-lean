namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpUnicodeError.Program × Nat × Nat := regExpUnicodeErrorSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpUnicodeScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpUnicodeScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpUnicodeScan.first proposal.1 = proposal.2.2.1 :=
  RegExpUnicodeScan.first_width width start
theorem right : RegExpUnicodeScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpUnicodeScan.second_offset width suffix continuation
theorem joined : RegExpUnicodeScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpUnicodeScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpUnicodeScan.lex_stages splitText left right joined
theorem parse : RegExpUnicodeError.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpUnicodeError.check program = true := by kernel_rfl
theorem proved : ∀ strict, RegExpUnicodeError.Pass strict (script strict raw) :=
  fun strict => RegExpUnicodeError.pass_cut (strict := strict) bind comment lex parse evaluated

theorem composed : ∀ strict, RegExpUnicodeError.ErrorFlow.Pass strict (script strict raw) :=
  fun mode => RegExpUnicodeError.ErrorFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
