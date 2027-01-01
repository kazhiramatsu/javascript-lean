namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def modes : Destructuring.Write.Modes := .REQUIRED
def propertyHelper := HELPERS
def proposal : AsyncForWrite.Tokens × AsyncForWrite.Program := asyncForWriteSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncForWrite.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncForWrite.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.all modes propertyHelper = true := by kernel_rfl
theorem proved : ∀ strict, modes.includes strict = true →
    AsyncForWrite.Pass propertyHelper strict (script strict raw) :=
  AsyncForWrite.pass bind comment lex parse evaluated

theorem composed : ∀ strict, modes.includes strict = true →
    AsyncForWriteComposition.Pass propertyHelper strict (script strict raw) :=
  fun mode allowed => AsyncForWriteComposition.pass_iff.mpr (proved mode allowed)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
