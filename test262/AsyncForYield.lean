namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncForYield.Tokens × AsyncForYield.Program := asyncForYieldSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncForYield.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncForYield.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.all = true := by kernel_rfl
theorem proved : ∀ strict, AsyncForYield.Pass strict (script strict raw) :=
  AsyncForYield.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncForYield.lexAll AsyncForYield.parse strict (script strict raw)
      (fun q => ∃ first jobs last, ∃ obs : AsyncForYield.Summary, ForYieldClient.Runs w strict q first jobs last ∧
        jobs.flatMap AsyncForYield.marks = obs.path q ++ [.done] ∧
        last.tasks.lookup 0 = some (.settled (AsyncForYield.ready 0)) ∧ 0 < obs.last.call.id ∧
        last.tasks.lookup obs.last.call.id = some (.settled (AsyncForYield.reply obs.last.call.id obs.last.result)) ∧
        last.host.reports = [Async.undef]) :=
  fun strict _ _ _ sys w =>
    (ForYieldClient.file (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
