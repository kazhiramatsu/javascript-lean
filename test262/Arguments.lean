namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def required : Destructuring.Write.Modes := .REQUIRED
def proposal : SearchTrace ArgumentScripts.Program := argumentsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem mask : Lex.prepare body = .ok proposal.masked := by kernel_rfl
theorem ascii : (JsProof.bytes proposal.masked.1).all (fun c => c.toNat < 128) = true := by kernel_rfl
theorem clean : Assignments.stripComments proposal.masked.1 = some proposal.stripped := by kernel_rfl
theorem rewrite : Arrow.prepare proposal.stripped = some proposal.rewritten := by kernel_rfl
theorem plain : Source.lexAll proposal.rewritten = .ok proposal.plain := by kernel_rfl
theorem arrows : proposal.plain.all Arrow.adjacent = true := by kernel_rfl
theorem throws : Assignments.sameLine proposal.plain = true := by kernel_rfl
theorem scan : Assignments.lexAll proposal.masked.1 = .ok proposal.plain :=
  Assignments.lex_stages ascii clean rewrite plain arrows throws
theorem restored : Lex.restore proposal.masked.2 proposal.plain = .ok proposal.tokens := by kernel_rfl
theorem lex : SearchScripts.lexAll body = .ok proposal.tokens :=
  SearchScripts.lex_stages mask scan restored
theorem parse : ArgumentScripts.parseProgram proposal.tokens = proposal.statements.head? := by kernel_rfl
theorem evaluated : proposal.statements.head?.any (ArgumentScripts.check required HELPERS) = true := by kernel_rfl
theorem proved : ∀ strict, required.includes strict = true →
    ArgumentScripts.Pass HELPERS strict (script strict raw) ∧
      ArgumentScripts.Segmented HELPERS strict (script strict raw) := by
  intro strict included
  have checked := ArgumentScripts.pass bind comment lex parse evaluated strict included
  exact ⟨checked,checked.segmented⟩

theorem composed : ∀ strict, required.includes strict = true →
    ArgumentScripts.MapFlow.Pass HELPERS strict (script strict raw) :=
  fun mode included => ArgumentScripts.MapFlow.paired_iff.mpr (proved mode included)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
