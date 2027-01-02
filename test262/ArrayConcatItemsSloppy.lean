namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayConcatItems.Tokens × ArrayConcatItems.Program :=
  arrayConcatItemsSloppySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayConcatItems.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayConcatItems.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayConcatItems.verify .sloppy proposal.2 = true := by kernel_rfl
theorem proved : ArrayConcatItems.Pass .sloppy false (script false raw) :=
  ArrayConcatItems.passOne bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ArrayConcatItems.Pass .sloppy false (script false raw) ∧
    ArraySegment.Client ArrayConcatItems.lexAll ArrayConcatItems.parse
      (fun p => some p.begin) ConcatArguments.program
      false (script false raw) header body proposal.2 :=
  ⟨proved,
    ArraySegment.client false bind comment lex parse
      (ConcatArguments.replay (label := .sloppy) proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
