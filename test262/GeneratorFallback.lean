namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncGenEnter.Tokens × AsyncGenEnter.Program :=
  asyncGenEnterSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncGenEnter.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncGenEnter.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncGenEnter.check .localFallback proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncGenEnter.Pass .localFallback strict (script strict raw) :=
  AsyncGenEnter.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncGenEnter.lexAll AsyncGenEnter.parse strict (script strict raw)
      (fun p => p.profile = .localFallback ∧
        ∃ xs t, AsyncMachine.Ends (JsProof.Flow.Linear.Cell.right.embed (GeneratorEntry.plan p)) (w,p.fn.create) xs (w,t)) :=
  fun strict _ _ _ sys w =>
    (GeneratorEntry.file (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
