namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncClose.Tokens × AsyncClose.Program := asyncCloseSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncClose.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncClose.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncClose.Pass strict (script strict raw) :=
  AsyncClose.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncClose.lexAll AsyncClose.parse strict (script strict raw)
      (fun q => ∃ first log last, CloseClient.Runs w q first log last ∧
        AsyncClose.Frame q first last ∧ last.host.reports.length = 1) :=
  fun strict _ _ _ sys w =>
    (CloseClient.file (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
