namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayThis.Tokens × ArrayThis.Program :=
  arrayThisSloppySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayThis.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayThis.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayThis.verify (some false) proposal.2 = true := by kernel_rfl
theorem proved : ArrayThis.Pass (some false) false (script false raw) :=
  ArrayThis.passOne bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArrayThis.lexAll ArrayThis.parse false (script false raw)
      (fun p => p.form.mode = some false ∧ ∃ z, CallbackThis.Seen p false z) :=
  fun _ _ _ sys s =>
    Accepted.consequence (((CallbackThis.file (sys := sys) (s := s)).mp proved).2)
      (fun _ ok => ⟨ok.1.symm,ok.2 false (.inr rfl)⟩)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
