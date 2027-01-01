namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : SearchTrace SearchEffects.Statement := searchEffectsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem normalized : SearchEffects.prepare body = .ok proposal.normalized := by kernel_rfl
theorem mask : Lex.prepare proposal.normalized = .ok proposal.masked := by kernel_rfl
theorem ascii : (JsProof.bytes proposal.masked.1).all (fun c => c.toNat < 128) = true := by kernel_rfl
theorem clean : Assignments.stripComments proposal.masked.1 = some proposal.stripped := by kernel_rfl
theorem rewrite : Arrow.prepare proposal.stripped = some proposal.rewritten := by kernel_rfl
theorem plain : Source.lexAll proposal.rewritten = .ok proposal.plain := by kernel_rfl
theorem arrows : proposal.plain.all Arrow.adjacent = true := by kernel_rfl
theorem throws : Assignments.sameLine proposal.plain = true := by kernel_rfl
theorem scan : Assignments.lexAll proposal.masked.1 = .ok proposal.plain :=
  Assignments.lex_stages ascii clean rewrite plain arrows throws
theorem restored : Lex.restore proposal.masked.2 proposal.plain = .ok proposal.tokens := by kernel_rfl
theorem lines : SearchEffects.boundaries proposal.tokens = true := by kernel_rfl
theorem lex : SearchEffects.lexAll body = .ok proposal.tokens :=
  SearchEffects.lex_stages normalized mask scan restored lines
theorem parse : SearchEffects.parse proposal.tokens = some proposal.statements := by kernel_rfl
theorem evaluated : SearchEffects.check proposal.statements = true := by kernel_rfl
theorem proved : ∀ strict, SearchEffects.Pass strict (script strict raw) :=
  SearchEffects.pass bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, SearchEffects.HookFlow.Pass strict (script strict raw) :=
  fun mode => SearchEffects.HookFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
