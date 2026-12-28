namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpInvalidControl.Program × Nat × Nat := regExpInvalidControlSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpInvalidControlScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpInvalidControlScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpInvalidControlScan.first proposal.1 = proposal.2.2.1 :=
  RegExpInvalidControlScan.first_width width start
theorem right : RegExpInvalidControlScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpInvalidControlScan.second_offset width suffix continuation
theorem joined : RegExpInvalidControlScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpInvalidControlScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpInvalidControlScan.lex_stages splitText left right joined
theorem parse : RegExpInvalidControl.parse tokens = some program := by kernel_rfl
theorem part0 : RegExpInvalidControl.Parts.block program 0 = true := by kernel_rfl
theorem part1 : RegExpInvalidControl.Parts.block program 1 = true := by kernel_rfl
theorem part2 : RegExpInvalidControl.Parts.block program 2 = true := by kernel_rfl
theorem part3 : RegExpInvalidControl.Parts.block program 3 = true := by kernel_rfl
theorem part4 : RegExpInvalidControl.Parts.block program 4 = true := by kernel_rfl
theorem part5 : RegExpInvalidControl.Parts.block program 5 = true := by kernel_rfl
theorem part6 : RegExpInvalidControl.Parts.block program 6 = true := by kernel_rfl
theorem part7 : RegExpInvalidControl.Parts.block program 7 = true := by kernel_rfl
theorem part8 : RegExpInvalidControl.Parts.block program 8 = true := by kernel_rfl
theorem part9 : RegExpInvalidControl.Parts.block program 9 = true := by kernel_rfl
theorem part10 : RegExpInvalidControl.Parts.block program 10 = true := by kernel_rfl
theorem part11 : RegExpInvalidControl.Parts.block program 11 = true := by kernel_rfl
theorem part12 : RegExpInvalidControl.Parts.block program 12 = true := by kernel_rfl
theorem part13 : RegExpInvalidControl.Parts.block program 13 = true := by kernel_rfl
theorem part14 : RegExpInvalidControl.Parts.block program 14 = true := by kernel_rfl
theorem part15 : RegExpInvalidControl.Parts.block program 15 = true := by kernel_rfl
theorem part16 : RegExpInvalidControl.Parts.block program 16 = true := by kernel_rfl
theorem part17 : RegExpInvalidControl.Parts.block program 17 = true := by kernel_rfl
theorem part18 : RegExpInvalidControl.Parts.block program 18 = true := by kernel_rfl
theorem part19 : RegExpInvalidControl.Parts.block program 19 = true := by kernel_rfl
theorem part20 : RegExpInvalidControl.Parts.block program 20 = true := by kernel_rfl
theorem part21 : RegExpInvalidControl.Parts.block program 21 = true := by kernel_rfl
theorem part22 : RegExpInvalidControl.Parts.block program 22 = true := by kernel_rfl
theorem part23 : RegExpInvalidControl.Parts.block program 23 = true := by kernel_rfl
theorem part24 : RegExpInvalidControl.Parts.block program 24 = true := by kernel_rfl
theorem part25 : RegExpInvalidControl.Parts.block program 25 = true := by kernel_rfl
theorem suffixDone : RegExpInvalidControl.Parts.remaining program 26 = true := by kernel_rfl
theorem evaluated : RegExpInvalidControl.check program = true := by
  apply RegExpInvalidControl.Parts.checked
  apply RegExpInvalidControl.Parts.step part0
  apply RegExpInvalidControl.Parts.step part1
  apply RegExpInvalidControl.Parts.step part2
  apply RegExpInvalidControl.Parts.step part3
  apply RegExpInvalidControl.Parts.step part4
  apply RegExpInvalidControl.Parts.step part5
  apply RegExpInvalidControl.Parts.step part6
  apply RegExpInvalidControl.Parts.step part7
  apply RegExpInvalidControl.Parts.step part8
  apply RegExpInvalidControl.Parts.step part9
  apply RegExpInvalidControl.Parts.step part10
  apply RegExpInvalidControl.Parts.step part11
  apply RegExpInvalidControl.Parts.step part12
  apply RegExpInvalidControl.Parts.step part13
  apply RegExpInvalidControl.Parts.step part14
  apply RegExpInvalidControl.Parts.step part15
  apply RegExpInvalidControl.Parts.step part16
  apply RegExpInvalidControl.Parts.step part17
  apply RegExpInvalidControl.Parts.step part18
  apply RegExpInvalidControl.Parts.step part19
  apply RegExpInvalidControl.Parts.step part20
  apply RegExpInvalidControl.Parts.step part21
  apply RegExpInvalidControl.Parts.step part22
  apply RegExpInvalidControl.Parts.step part23
  apply RegExpInvalidControl.Parts.step part24
  apply RegExpInvalidControl.Parts.step part25
  exact suffixDone
theorem proved : ∀ strict, RegExpInvalidControl.Pass strict (script strict raw) :=
  fun strict => RegExpInvalidControl.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
