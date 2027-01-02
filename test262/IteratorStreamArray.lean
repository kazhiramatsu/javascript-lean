namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorStream.Tokens × IteratorStream.Program :=
  iteratorStreamArraySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorStream.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorStream.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem usesHelper : proposal.2.helper = true := by kernel_rfl
theorem sloppy : (proposal.2.run false).isSome = true := by kernel_rfl
theorem strict : (proposal.2.run true).isSome = true := by kernel_rfl
theorem evaluated : proposal.2.helpers = true :=
  IteratorStream.accept_iff.mpr (fun mode =>
    match mode with
    | false => ⟨usesHelper, IteratorStream.run_success.mp sloppy⟩
    | true => ⟨usesHelper, IteratorStream.run_success.mp strict⟩)
theorem proved : ∀ strict, IteratorStream.Pass true strict (script strict raw) :=
  IteratorStream.passBoth (helpers := true) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorStreamScript.Script true strict (script strict raw) :=
  fun strict => IteratorStreamScript.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
