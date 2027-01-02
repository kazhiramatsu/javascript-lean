namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def required : Destructuring.Write.Modes := .REQUIRED
def proposal : SyncEvalParams.Tokens × SyncEvalParams.Program :=
  syncEvalParamsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SyncEvalParams.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : SyncEvalParams.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : SyncEvalParams.check required proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, required.includes strict = true → SyncEvalParams.Pass strict (script strict raw) :=
  SyncEvalParams.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, required.includes strict = true →
    ParamEval.Source strict (script strict raw) ∧
    ∀ mode src, ParamEval.Source mode src → ParamEval.InOrder strict (script strict raw) mode src :=
  fun strict enabled =>
    let run := ParamEval.file.mp (proved strict enabled)
    ⟨run,fun _ _ next => ParamEval.in_order run next⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
