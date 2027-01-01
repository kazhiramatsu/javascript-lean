namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × SymbolRegistryRealm.Program × Nat × Nat := symbolRegistryRealmSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : DataViewNumericScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    DataViewNumericScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : DataViewNumericScan.first proposal.1 = proposal.2.2.1 :=
  DataViewNumericScan.first_width width start
theorem right : DataViewNumericScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  DataViewNumericScan.second_offset width suffix continuation
theorem joined : DataViewNumericScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : DataViewNumericScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  DataViewNumericScan.lex_stages splitText left right joined
theorem parse : SymbolRegistryRealm.parse tokens = some program := by kernel_rfl
theorem evaluated : SymbolRegistryRealm.check program = true := by kernel_rfl
theorem proved : ∀ strict, SymbolRegistryRealm.Pass strict (script strict raw) :=
  SymbolRegistryRealm.pass_cut bind comment lex parse evaluated

theorem composed : ∀ strict, SymbolRegistryScript.RegistryFlow.Pass true strict (script strict raw) :=
  fun mode => SymbolRegistryScript.RegistryFlow.realm_pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
