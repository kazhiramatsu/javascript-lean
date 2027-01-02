namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × TypedArrayDirectWrite.Program × Nat × Nat := typedArrayDirectWriteSnapshot% "Case0.body"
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
theorem parse : TypedArrayDirectWrite.parse tokens = some program := by kernel_rfl
theorem evaluated : TypedArrayDirectWrite.check program = true := by kernel_rfl
theorem proved : ∀ strict, TypedArrayDirectWrite.Pass strict (script strict raw) :=
  TypedArrayDirectWrite.pass_cut bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    ∃ a b, Accepted JsProof.Flow.Linear.machine w (TypedArrayResizeScan.lexCut a b)
      TypedArrayDirectWrite.parse strict (script strict raw) TypedDirectFile.Evidence :=
  fun strict _ w =>
    (TypedDirectFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
