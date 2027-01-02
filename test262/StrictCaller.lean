namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × StrictCaller.Program := strictCallerSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : StrictCaller.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : StrictCaller.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : StrictCaller.check FORWARD_DYNAMIC proposal.2 = true := by kernel_rfl
theorem proved : StrictCaller.Pass FORWARD_DYNAMIC (script true raw) :=
  StrictCaller.pass bind comment lex parse accepted

theorem composed : StrictCallerComposition.Pass FORWARD_DYNAMIC (script true raw) :=
  StrictCallerComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
