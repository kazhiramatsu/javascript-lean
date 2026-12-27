namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : DeleteScript.Tokens × DeleteScript.Program :=
  deleteScriptSloppySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : DeleteScript.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : DeleteScript.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.sloppy = true := by kernel_rfl
theorem proved : DeleteScript.Pass false (script false raw) :=
  DeleteScript.passSloppy bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
