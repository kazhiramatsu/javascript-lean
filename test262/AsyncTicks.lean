namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncTicks.Tokens × AsyncTicks.Program := asyncTicksSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncTicks.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncTicks.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncTicks.Pass strict (script strict raw) :=
  AsyncTicks.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncTicks.lexAll AsyncTicks.parse strict (script strict raw)
      (fun p => ∃ s js t, TickClient.Runs w p s js t ∧
        t.cursor.trace.filterMap AsyncTicks.Mark.clock = p.ticks ∧
        t.cursor.observed = some p.expected ∧ t.cursor.actual p = p.expected) :=
  fun strict _ _ _ sys w =>
    (TickClient.file (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
