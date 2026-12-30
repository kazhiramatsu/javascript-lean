namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpSplitInherited.Program × Nat × Nat := regExpSplitInheritedSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpArrowScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpArrowScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpArrowScan.first proposal.1 = proposal.2.2.1 :=
  RegExpArrowScan.first_width width start
theorem right : RegExpArrowScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpArrowScan.second_offset width suffix continuation
theorem joined : RegExpArrowScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpArrowScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpArrowScan.lex_stages splitText left right joined
theorem parse : RegExpSplitInherited.parse tokens = some program := by kernel_rfl
def checkpoint : RegExpSplitInherited.Ticket := regExpSplitInheritedCut% "Case0.body"
theorem phase : RegExpSplitInherited.phase program = some checkpoint.snapshot := by kernel_rfl
theorem finish : (RegExpSplitInherited.finish program checkpoint.snapshot).isSome = true :=
  by kernel_rfl
theorem evaluated : RegExpSplitInherited.check program = true :=
  RegExpSplitInherited.resumed phase finish
theorem proved : ∀ strict, RegExpSplitInherited.Pass strict (script strict raw) :=
  fun strict => RegExpSplitInherited.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
