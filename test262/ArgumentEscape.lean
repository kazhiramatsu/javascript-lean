namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × ArgumentEscape.Program × Nat × Nat := argumentEscapeSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : FrameScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    FrameScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : FrameScan.first proposal.1 = proposal.2.2.1 :=
  FrameScan.first_width width start
theorem right : FrameScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  FrameScan.second_offset width suffix continuation
theorem joined : ArrayScan.combine body proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : FrameScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  FrameScan.lex_stages splitText left right joined
theorem parse : ArgumentEscape.parse tokens = some program := by kernel_rfl
theorem sloppy : ArgumentEscape.inMode false program = true := by kernel_rfl
theorem strictMode : ArgumentEscape.inMode true program = true := by kernel_rfl
theorem evaluated : ArgumentEscape.check program = true := by
  rw [ArgumentEscape.check,Bool.and_eq_true]
  exact ⟨sloppy,strictMode⟩
theorem proved : ∀ strict, ArgumentEscape.Pass strict (script strict raw) :=
  ArgumentEscape.pass_cut bind comment lex parse evaluated

theorem composed : ∀ strict, ArgumentEscape.EscapeFlow.Pass strict (script strict raw) :=
  fun mode => ArgumentEscape.EscapeFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
