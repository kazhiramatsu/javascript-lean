namespace Case0

def header := include_str "Case0.header"
def proposal : BufferConversions.Packet := bufferConversions% "Case0.body"
def body := BufferConversions.render proposal.program
-- The observer compares this exact expression, including every LF, with the pinned file.
def raw := header ++ body

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : BufferConversions.sized proposal.program = true := by kernel_rfl
theorem proved : ∀ strict, BufferConversions.Pass strict (script strict raw) :=
  BufferConversions.pass_both proposal comment evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    ∃ p, Accepted JsProof.Flow.Linear.machine w (fun text => .ok text)
      (Files.spelled BufferConversions.render p) strict (script strict raw) ImmutableConversionFile.Evidence :=
  fun strict _ w =>
    (ImmutableConversionFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
