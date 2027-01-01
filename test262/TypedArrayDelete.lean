namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × TypedArrayDelete.Program × Nat × Nat := typedArrayDeleteSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : TypedArrayResizeScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    TypedArrayResizeScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : TypedArrayResizeScan.first proposal.1 = proposal.2.2.1 :=
  TypedArrayResizeScan.first_width width start
theorem right : TypedArrayResizeScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  TypedArrayResizeScan.second_offset width suffix continuation
theorem joined : TypedArrayResizeScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : TypedArrayResizeScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  TypedArrayResizeScan.lex_stages splitText left right joined
theorem parse : TypedArrayDelete.parse tokens = some program := by kernel_rfl
theorem cap : program.detach = false := by kernel_rfl
theorem sloppy : TypedArrayDelete.check false program = true := by kernel_rfl
theorem strict : TypedArrayDelete.check true program = true := by kernel_rfl
theorem proved : ∀ mode, TypedArrayDelete.Pass false mode (script mode raw) :=
  TypedArrayDelete.pass_both bind comment lex parse cap sloppy strict

theorem composed : ∀ mode, TypedArrayDeleteComposition.Pass false mode (script mode raw) :=
  fun mode => TypedArrayDeleteComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
