namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × ForwardScripts.Script × Nat × Nat := forwardSnapshot% "Case0.body"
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
theorem parse : ForwardScripts.parse tokens = some program := by kernel_rfl
theorem sloppy : ForwardScripts.inMode false program = true := by kernel_rfl
theorem strictMode : ForwardScripts.inMode true program = true := by kernel_rfl
theorem evaluated : ForwardScripts.check program = true := by
  rw [ForwardScripts.check,Bool.and_eq_true]
  exact ⟨sloppy,strictMode⟩
theorem proved : ∀ strict, ForwardScripts.Pass strict (script strict raw) :=
  ForwardScripts.pass_cut bind comment lex parse evaluated

theorem composed : ∀ strict, ForwardScripts.ForwardFlow.Pass strict (script strict raw) :=
  fun mode => ForwardScripts.ForwardFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
