namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncYieldIdentifier.Tokens × AsyncYieldIdentifier.Program :=
  asyncYieldIdentifierSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncYieldIdentifier.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncYieldIdentifier.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncYieldIdentifier.check true proposal.2 = true := by kernel_rfl
theorem proved : AsyncYieldIdentifier.Pass true (script false raw) :=
  AsyncYieldIdentifier.pass bind comment lex parse evaluated

theorem queue : PromiseSpec.Source AsyncYieldIdentifier.lexAll AsyncYieldIdentifier.parse
    AsyncYieldIdentifier.driver false (script false raw) := by
  apply PromiseSpec.source_iff.mpr
  obtain ⟨ts,p,tokens,read,_,pass⟩ := proved
  exact ⟨ts,p,tokens,read,pass⟩

theorem reactions : AsyncYieldIdentifier.Interpreted true (script false raw) :=
  AsyncYieldIdentifier.interpreted_iff.mpr proved

open JsProof.JSCert.Registered in
theorem composed : ∀ (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncYieldIdentifier.lexAll AsyncYieldIdentifier.parse false (script false raw)
      (fun p => p.asynchronous = true ∧ YieldName.asynchronous w p) :=
  fun _ _ _ sys w =>
    (YieldName.file (sys := sys) (w := w)).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
