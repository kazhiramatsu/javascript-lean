namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpStickyTable.Program × Nat × Nat := regExpStickyTableSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpFlagEntriesScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpFlagEntriesScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpFlagEntriesScan.first proposal.1 = proposal.2.2.1 :=
  RegExpFlagEntriesScan.first_width width start
theorem right : RegExpFlagEntriesScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpFlagEntriesScan.second_offset width suffix continuation
theorem joined : RegExpFlagEntriesScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpFlagEntriesScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpFlagEntriesScan.lex_stages splitText left right joined
theorem parse : RegExpStickyTable.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpStickyTable.check program = true := regExpStickyTableRows% "Case0.body"
theorem proved : ∀ strict, RegExpStickyTable.Pass strict (script strict raw) :=
  fun strict => RegExpStickyTable.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
