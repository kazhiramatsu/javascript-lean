namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : YieldLiteral.Tokens × YieldLiteral.Program :=
  yieldLiteralSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : YieldLiteral.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : YieldLiteral.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : YieldLiteral.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, YieldLiteral.Pass strict (script strict raw) :=
  YieldLiteral.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w YieldLiteral.lexAll YieldLiteral.parse strict (script strict raw)
      (fun p => LiteralClient.Compatible p.plan (YieldLiteral.answers p)) ∧
    Accepted JsProof.Flow.Linear.machine w YieldLiteral.lexAll YieldLiteral.parse strict (script strict raw)
      (fun p => ∃ u, LiteralClient.Report p.plan none (YieldLiteral.answers p) u) :=
  fun strict _ w =>
    ⟨(LiteralClient.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict),
      (LiteralClient.checked (sys := JsProof.Flow.Linear.machine) (w := w)).mp
        ⟨_,_,lexedWith _ bind comment lex strict,parse,evaluated⟩⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
