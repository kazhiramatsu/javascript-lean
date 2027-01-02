namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayThis.Tokens × ArrayThis.Program :=
  arrayThisSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayThis.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayThis.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayThis.verify none proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayThis.Pass none strict (script strict raw) :=
  ArrayThis.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArrayThis.lexAll ArrayThis.parse strict (script strict raw)
      (fun p => p.form.mode = none ∧ ∀ m, ∃ z, CallbackThis.Seen p m z) :=
  fun strict _ _ _ sys s =>
    Accepted.consequence (((CallbackThis.file (sys := sys) (s := s)).mp (proved strict)).2)
      (fun _ ok => ⟨ok.1.symm,fun m => ok.2 m (.inl rfl)⟩)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
