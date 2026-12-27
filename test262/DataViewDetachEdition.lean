namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × DataViewDetachEdition.Program × DataViewDetachEdition.Finding × Nat × Nat := dataViewDetachEditionSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def hit := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : DataViewScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    DataViewScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : DataViewScan.first proposal.1 = proposal.2.2.1 :=
  DataViewScan.first_width width start
theorem right : DataViewScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  DataViewScan.second_offset width suffix continuation
theorem joined : DataViewScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : DataViewScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  DataViewScan.lex_stages splitText left right joined
theorem parse : DataViewDetachEdition.parse tokens = some program := by kernel_rfl
theorem evaluated : DataViewDetachEdition.diagnose program = some hit := by kernel_rfl
theorem diagnostic : ∀ strict, DataViewDetachEdition.Mismatch hit strict (script strict raw) :=
  DataViewDetachEdition.mismatch_cut bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
