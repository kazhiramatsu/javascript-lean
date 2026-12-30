namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpOwnGroups.Program × RegExpOwnGroups.Checkpoint × Nat × Nat := regExpOwnGroupsSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def point := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpScan.first proposal.1 = proposal.2.2.1 :=
  RegExpScan.first_width width start
theorem right : RegExpScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpScan.second_offset width suffix continuation
theorem joined : RegExpScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpScan.lex_stages splitText left right joined
theorem parse : RegExpOwnGroups.parse tokens = some program := by kernel_rfl
def state := RegExpOwnGroups.resumeAt program point
theorem captured : RegExpOwnGroups.setup program = some state := by kernel_rfl
theorem completed : (RegExpOwnGroups.finish program state).isSome = true := by kernel_rfl
theorem evaluated : RegExpOwnGroups.check program = true :=
  RegExpOwnGroups.replay program point captured completed
theorem proved : ∀ strict, RegExpOwnGroups.Pass strict (script strict raw) :=
  fun strict => RegExpOwnGroups.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
