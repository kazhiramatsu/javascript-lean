namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × List RangeScripts.Statement × RangeScripts.Realm × Nat × Nat := rangeSnapshot% "Case0.body"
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
theorem parse : RangeScripts.parse tokens = some program := by kernel_rfl
theorem witness : RangeScripts.admitted false program = true :=
  by kernel_rfl
theorem prefixRun :
    RangeScripts.execute RangeScripts.initial (RangeScripts.before program) = some checkpoint :=
  by kernel_rfl
theorem suffixRun :
    (RangeScripts.execute checkpoint (RangeScripts.after program)).isSome = true := by kernel_rfl
theorem evaluated : RangeScripts.check false program = true :=
  RangeScripts.checked_parts witness prefixRun suffixRun
theorem proved : ∀ strict, RangeScripts.Pass false strict (script strict raw) :=
  RangeScripts.pass_cut bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, RangeScripts.RangeFlow.Pass false strict (script strict raw) :=
  fun mode => RangeScripts.RangeFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
