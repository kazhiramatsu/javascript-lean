namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayConcatSparse.Tokens × ArrayConcatSparse.Program :=
  arrayConcatSparseSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayConcatSparse.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayConcatSparse.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayConcatSparse.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayConcatSparse.Pass strict (script strict raw) :=
  ArrayConcatSparse.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ArrayConcatSparse.Pass strict (script strict raw) ∧
    ArraySegment.Client ArrayConcatSparse.lexAll ArrayConcatSparse.parse
      (fun p => some p.initial) ConcatPhases.Sparse.pair
      strict (script strict raw) header body proposal.2 :=
  fun strict => ⟨proved strict,
    ArraySegment.client strict bind comment lex parse
      (ConcatPhases.Sparse.replay proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
