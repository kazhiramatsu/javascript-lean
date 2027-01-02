namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Lex.Tokens × List Positive.Statement := snapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Lex.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Positive.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.all Positive.Statement.check = true := by kernel_rfl
theorem proved : ∀ strict, Positive.Pass strict (script strict raw) :=
  Positive.pass bind comment lex parse (by intro e; cases e) evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    ∃ h input, script strict raw = script strict (h ++ input) ∧ headerGrammar h = true ∧
      JsProof.Flow.Runs sys ((decode Lex.lexAll Positive.parse input).bind Assertions.nonempty) s () s :=
  fun strict _ _ _ sys s => (Assertions.positive (sys := sys) (s := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
