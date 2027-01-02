namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option RegExpSetScan.Tokens × Option RegExpSetScan.Tokens ×
    RegExpSetScan.Tokens × RegExpCodePoint.Program × Nat × Nat := regExpCodePointSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpSetScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpSetScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpSetScan.first proposal.1 = proposal.2.2.1 :=
  RegExpSetScan.first_width width start
theorem right : RegExpSetScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpSetScan.second_offset width suffix continuation
theorem joined : RegExpSetScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpSetScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpSetScan.lex_stages splitText left right joined
theorem parse : RegExpCodePoint.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpCodePoint.check program = true := by kernel_rfl
theorem proved : ∀ strict, RegExpCodePoint.Pass strict (script strict raw) :=
  fun strict => RegExpCodePoint.pass_cut (strict := strict) bind comment lex parse evaluated

theorem composed : ∀ strict, RegExpSetSite.SiteFlow.CodePoints strict (script strict raw) :=
  fun mode => RegExpSetSite.SiteFlow.codePoint_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
