namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringMatcher.Program × Nat × Nat := stringMatcherSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : StringFlagsScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    StringFlagsScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : StringFlagsScan.first proposal.1 = proposal.2.2.1 :=
  StringFlagsScan.first_width width start
theorem right : StringFlagsScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  StringFlagsScan.second_offset width suffix continuation
theorem joined : StringFlagsScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : StringFlagsScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  StringFlagsScan.lex_stages splitText left right joined
theorem parse : StringMatcher.parse tokens = some program := by kernel_rfl
theorem evaluated : StringMatcher.check program = true := by kernel_rfl
theorem proved : ∀ strict, StringMatcher.Pass strict (script strict raw) :=
  fun strict => StringMatcher.pass_cut (strict := strict) bind comment lex parse evaluated

theorem composed : ∀ strict, StringMatcher.MatcherFlow.Pass strict (script strict raw) :=
  fun mode => StringMatcher.MatcherFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
