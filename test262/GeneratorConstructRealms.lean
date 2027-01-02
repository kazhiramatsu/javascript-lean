namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncConstruct.Tokens × AsyncConstruct.Foreign.Script :=
  foreignConstructSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncConstruct.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncConstruct.Foreign.parseSource proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncConstruct.Foreign.checkedFor 2 proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncConstruct.Foreign.Pass 2 strict (script strict raw) :=
  AsyncConstruct.Foreign.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncConstruct.lexAll AsyncConstruct.Foreign.parseSource strict (script strict raw)
      (fun p => p.realms = 2 ∧ AsyncCounter.executes w p) :=
  fun strict _ _ _ sys w =>
    (AsyncCounter.file (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
