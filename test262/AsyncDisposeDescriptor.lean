namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncDispose.Tokens × AsyncDispose.Program :=
  asyncDisposeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncDispose.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncDispose.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncDispose.verify .descriptor proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncDispose.Pass .descriptor strict (script strict raw) :=
  AsyncDispose.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncDispose.lexAll AsyncDispose.parse strict (script strict raw)
      (fun p => p.profile = .descriptor ∧
        AsyncMachine.Ends (JsProof.Flow.Linear.Cell.right.embed Disposal.locate) (w,AsyncDispose.realm true) () (w,AsyncDispose.realm true) ∧
        Disposal.Seen w p) :=
  fun strict _ _ _ sys w =>
    (Disposal.file (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
