namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncNative.Tokens × AsyncNative.Path :=
  asyncNativeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncNative.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncNative.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncNative.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncNative.Pass strict (script strict raw) :=
  AsyncNative.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AsyncNative.lexAll AsyncNative.parse strict (script strict raw) (fun p => AsyncMachine.Ends (JsProof.Flow.Linear.Cell.right.embed (NativeClient.expect p)) (w,[]) () (w,p.enter ++ [.caught])) :=
  fun strict _ w =>
    (NativeClient.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
