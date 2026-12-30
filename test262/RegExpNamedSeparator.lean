namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpNamedSeparator.Program × WorldReplay.Delta × Nat × Nat := regExpNamedSeparatorSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def delta := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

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
theorem parse : RegExpNamedSeparator.parse tokens = some program := by kernel_rfl
theorem nonempty : program.isEmpty = false := by kernel_rfl
def resumed := WorldReplay.checkpoint RegExpNamedSeparator.initial [delta] 1
theorem first : RegExpNamedSeparator.run RegExpNamedSeparator.initial (program.take 1) =
    some resumed := by kernel_rfl
theorem remaining : (RegExpNamedSeparator.run resumed (program.drop 1)).isSome = true := by kernel_rfl
theorem evaluated : RegExpNamedSeparator.check program = true :=
  RegExpNamedSeparator.staged (d := delta) nonempty first remaining
theorem proved : ∀ strict, RegExpNamedSeparator.Pass strict (script strict raw) :=
  fun strict => RegExpNamedSeparator.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
