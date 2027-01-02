namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayLive.Tokens × ArrayLive.Program :=
  arrayLiveSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayLive.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayLive.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayLive.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayLive.Pass false strict (script strict raw) :=
  ArrayLive.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArrayLive.lexAll ArrayLive.parse strict (script strict raw)
      (fun p => ∃ tr z, CallbackResult.Live.Seen p tr z) :=
  fun strict _ _ _ sys s =>
    Accepted.consequence ((CallbackResult.Live.file (sys := sys) (s := s)).mp (proved strict))
      (fun _ ok => ok.2)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
