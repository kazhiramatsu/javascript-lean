namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncFactory.Tokens × AsyncFactory.Program :=
  asyncFactorySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncFactory.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncFactory.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncFactory.checkFor .intrinsic proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncFactory.Pass .intrinsic strict (script strict raw) :=
  AsyncFactory.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncFactory.lexAll AsyncFactory.parse strict (script strict raw)
      (fun p => AsyncFactory.policy p = some .intrinsic ∧ FactoryScript.executes w p) :=
  fun strict _ _ _ sys w =>
    (FactoryScript.file (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
