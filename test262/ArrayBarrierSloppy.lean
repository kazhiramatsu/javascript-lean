namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayBarrier.Tokens × ArrayBarrier.Program :=
  arrayBarrierSloppySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayBarrier.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayBarrier.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayBarrier.verify (some false) proposal.2 = true := by kernel_rfl
theorem proved : ArrayBarrier.Pass (some false) false (script false raw) :=
  ArrayBarrier.passOne bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArrayBarrier.lexAll ArrayBarrier.parse false (script false raw)
      (fun p => ∃ a b, CallbackBarrier.Paired p a b) :=
  fun _ _ _ sys s =>
    Accepted.consequence (((CallbackBarrier.file (sys := sys) (s := s)).mp proved).2.2)
      (fun _ ok => ok.2)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
