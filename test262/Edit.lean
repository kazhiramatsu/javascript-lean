namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × List EditScripts.Statement × EditScripts.Realm × Nat × Nat := editSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def checkpoint := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : ArrayScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    ArrayScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : ArrayScan.first proposal.1 = proposal.2.2.1 :=
  ArrayScan.first_width width start
theorem right : ArrayScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  ArrayScan.second_offset width suffix continuation
theorem joined : ArrayScan.combine body proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : ArrayScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  ArrayScan.lex_stages splitText left right joined
theorem parse : EditScripts.parse tokens = some program := by kernel_rfl
theorem witness : (program.any EditScripts.invokes && program.any EditScripts.asserts) = true :=
  by kernel_rfl
theorem prefixRun :
    EditScripts.execute EditScripts.initial (EditScripts.before program) = some checkpoint :=
  by kernel_rfl
theorem suffixRun :
    (EditScripts.execute checkpoint (EditScripts.after program)).isSome = true := by kernel_rfl
theorem evaluated : EditScripts.check program = true :=
  EditScripts.checked_parts witness prefixRun suffixRun
theorem proved : ∀ strict, EditScripts.Pass strict (script strict raw) :=
  EditScripts.pass_cut bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, EditScripts.EditFlow.Pass strict (script strict raw) :=
  fun mode => EditScripts.EditFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
