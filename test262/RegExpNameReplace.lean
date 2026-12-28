namespace Case0
open RegExpNameReplace

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option RegExpNameScan.Tokens × Option RegExpNameScan.Tokens ×
    RegExpNameScan.Tokens × List RegExpNameReplace.Block × Nat × Nat := regExpNameReplaceSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def block (i : Nat) := (proposal.2.2.2.2.2.1.drop i).headD ⟨[],[]⟩
def blocks := [block 0,block 1,block 2,block 3,block 4,block 5,block 6,block 7]
def program := combined blocks
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpNameScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpNameScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpNameScan.first proposal.1 = proposal.2.2.1 :=
  RegExpNameScan.first_width width start
theorem right : RegExpNameScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpNameScan.second_offset width suffix continuation
theorem joined : RegExpNameScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpNameScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpNameScan.lex_stages splitText left right joined
theorem parse : RegExpNameReplace.parse tokens = some program := by kernel_rfl
def heap0 := RegExpNameReplace.initial
def heap1 := extend heap0 (block 0)
theorem section0 : execute (block 0).statements heap0 = some heap1 := by kernel_rfl
def heap2 := extend heap1 (block 1)
theorem section1 : execute (block 1).statements heap1 = some heap2 := by kernel_rfl
def heap3 := extend heap2 (block 2)
theorem section2 : execute (block 2).statements heap2 = some heap3 := by kernel_rfl
def heap4 := extend heap3 (block 3)
theorem section3 : execute (block 3).statements heap3 = some heap4 := by kernel_rfl
def heap5 := extend heap4 (block 4)
theorem section4 : execute (block 4).statements heap4 = some heap5 := by kernel_rfl
def heap6 := extend heap5 (block 5)
theorem section5 : execute (block 5).statements heap5 = some heap6 := by kernel_rfl
def heap7 := extend heap6 (block 6)
theorem section6 : execute (block 6).statements heap6 = some heap7 := by kernel_rfl
def heap8 := extend heap7 (block 7)
theorem section7 : execute (block 7).statements heap7 = some heap8 := by kernel_rfl
theorem evaluated : Chain RegExpNameReplace.initial blocks := by
  refine .cons section0 ?_
  refine .cons section1 ?_
  refine .cons section2 ?_
  refine .cons section3 ?_
  refine .cons section4 ?_
  refine .cons section5 ?_
  refine .cons section6 ?_
  refine .cons section7 ?_
  exact .nil
theorem proved : ∀ strict, RegExpNameReplace.Pass strict (script strict raw) :=
  fun strict => RegExpNameReplace.pass_blocks (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
