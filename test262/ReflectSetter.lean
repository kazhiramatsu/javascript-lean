namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def required : Destructuring.Write.Modes := .REQUIRED
def proposal : SearchTrace ReflectSetter.Code := reflectSetterSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem normalized : SearchEffects.prepare body = .ok proposal.normalized := by kernel_rfl
theorem mask : Lex.prepare proposal.normalized = .ok proposal.masked := by kernel_rfl
theorem clean : Assignments.stripComments proposal.masked.1 = some proposal.stripped := by kernel_rfl
theorem rewrite : Arrow.prepare proposal.stripped = some proposal.rewritten := by kernel_rfl
theorem plain : Source.lexAll proposal.rewritten = .ok proposal.plain := by kernel_rfl
theorem restored : Lex.restore proposal.masked.2 proposal.plain = .ok proposal.tokens := by kernel_rfl
theorem lex : ReflectSetter.lexAll body = .ok proposal.tokens :=
  EntrySequence.lex_stages normalized mask clean rewrite plain restored
theorem parse : ReflectSetter.parse proposal.tokens = some proposal.statements := by kernel_rfl
theorem evaluated : ReflectSetter.check required HELPERS proposal.statements = true := by kernel_rfl
theorem proved : ∀ strict, required.includes strict = true →
    ReflectSetter.Pass HELPERS strict (script strict raw) :=
  ReflectSetter.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
