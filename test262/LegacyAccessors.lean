namespace Case0

def helper : Bool := HELPERS
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : LegacyAccessors.Tokens × LegacyAccessors.Program :=
  legacyAccessorsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : LegacyAccessors.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : LegacyAccessors.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check helper = true := by kernel_rfl
theorem proved : ∀ strict, LegacyAccessors.Pass helper strict (script strict raw) :=
  LegacyAccessors.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, Accessors.Source helper strict (script strict raw) :=
  fun strict => Accessors.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
