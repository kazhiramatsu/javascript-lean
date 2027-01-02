namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : GeneratorAwait.Tokens × GeneratorAwait.Program :=
  generatorAwaitSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GeneratorAwait.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : GeneratorAwait.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GeneratorAwait.sloppy proposal.2 = true := by kernel_rfl
theorem proved : GeneratorAwait.Pass  false (script false raw) :=
  GeneratorAwait.passSloppy bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : Accepted JsProof.Flow.Linear.machine LiteralMethod.initial
      GeneratorAwait.lexAll GeneratorAwait.parse false (script false raw)
      (AwaitBinding.Completed false) :=
  AwaitBinding.file.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
