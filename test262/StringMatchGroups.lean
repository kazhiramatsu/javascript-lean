namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option RegExpNameScan.Tokens × Option RegExpNameScan.Tokens ×
    RegExpNameScan.Tokens × StringMatchGroups.Program × Nat × Nat := stringMatchGroupsSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpNameScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpNameScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpNameScan.first proposal.1 = proposal.2.2.1 :=
  RegExpNameScan.first_width width start
theorem right : RegExpNameScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpNameScan.second_offset width suffix continuation
theorem joined : RegExpNameScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpNameScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpNameScan.lex_stages splitText left right joined
theorem parse : StringMatchGroups.parse tokens = some program := by kernel_rfl
theorem evaluated : StringMatchGroups.check program = true := by kernel_rfl
theorem proved : ∀ strict, StringMatchGroups.Pass strict (script strict raw) :=
  fun strict => StringMatchGroups.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
