namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpDelimiter.Program × Nat × Nat := regExpDelimiterSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpDelimiterScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpDelimiterScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpDelimiterScan.first proposal.1 = proposal.2.2.1 :=
  RegExpDelimiterScan.first_width width start
theorem right : RegExpDelimiterScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpDelimiterScan.second_offset width suffix continuation
theorem joined : RegExpDelimiterScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpDelimiterScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpDelimiterScan.lex_stages splitText left right joined
theorem parse : RegExpDelimiter.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpDelimiter.check program = true := by kernel_rfl
theorem proved : ∀ strict, RegExpDelimiter.Pass strict (script strict raw) :=
  fun strict => RegExpDelimiter.pass_cut (strict := strict) bind comment lex parse evaluated

theorem composed : ∀ strict, RegExpDelimiter.DelimiterFlow.Pass strict (script strict raw) :=
  fun mode => RegExpDelimiter.DelimiterFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
