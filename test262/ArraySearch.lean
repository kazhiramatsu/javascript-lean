namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : SearchTrace SearchScripts.Statement := searchSnapshot% "Case0.body"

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
theorem original : (SearchScripts.Power.transformed proposal.tokens).flatMap
    SearchScripts.Power.Piece.input = proposal.tokens.map Lex.Token.kind := by kernel_rfl
theorem requests : SearchScripts.Power.calls (SearchScripts.Power.transformed proposal.tokens) =
    EXPECT_SEARCH_POWERS := by kernel_rfl
theorem parse : SearchScripts.Power.parse proposal.tokens = some proposal.statements := by kernel_rfl
theorem evaluated : SearchScripts.check proposal.statements = true := by kernel_rfl
theorem proved : ∀ strict, SearchScripts.Power.Pass EXPECT_SEARCH_POWERS strict (script strict raw) :=
  SearchScripts.Power.pass bind comment lex original requests parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, SearchScripts.SearchFlow.Pass EXPECT_SEARCH_POWERS strict (script strict raw) :=
  fun mode => SearchScripts.SearchFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
