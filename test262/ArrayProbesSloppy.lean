namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayProbes.Tokens × ArrayProbes.Program :=
  arrayProbesSloppySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayProbes.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayProbes.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayProbes.verify (some false) proposal.2 = true := by kernel_rfl
theorem proved : ArrayProbes.Pass (some false) false (script false raw) :=
  ArrayProbes.passOne bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArrayProbes.lexAll ArrayProbes.parse false (script false raw)
      (fun p => ∃ a b, SearchBarrier.Seen p a b) :=
  fun _ _ _ sys s =>
    Accepted.consequence (((SearchBarrier.file (sys := sys) (s := s)).mp proved).2.2)
      (fun _ ok => ok.2)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
