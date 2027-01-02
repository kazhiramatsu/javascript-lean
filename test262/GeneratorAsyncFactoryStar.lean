namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncConstruct.Tokens := asyncIntrinsicSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncConstruct.lexAll body = .ok proposal := by kernel_rfl
theorem parse : AsyncIntrinsic.read AsyncIntrinsic.name proposal = some () := by kernel_rfl
theorem proved : ∀ strict, AsyncIntrinsic.Pass strict (script strict raw) :=
  AsyncIntrinsic.pass bind comment lex parse

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncConstruct.lexAll (AsyncIntrinsic.read AsyncIntrinsic.name) strict (script strict raw)
      (fun _ => ∃ id t, AsyncMachine.Ends (JsProof.Flow.Linear.Cell.right.embed AsyncConstructor.generator) (w,AsyncMeta.initial .ctor) id (w,t) ∧
        AsyncIntrinsic.Result t id) :=
  fun strict _ _ _ sys w =>
    (AsyncConstructor.file (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
