namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringIndexHooks.Program × Nat × Nat := stringIndexHooksSnapshot% "Case0.body"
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
theorem parse : StringIndexHooks.parse tokens = some program := by kernel_rfl
theorem ready : StringIndexHooks.ready program = true := by kernel_rfl
theorem part0 : StringIndexHooks.allPassed (StringIndexHooks.firstThree
    (StringIndexHooks.chunk program 0)) = true := by kernel_rfl
theorem part1 : StringIndexHooks.allPassed (StringIndexHooks.firstThree
    (StringIndexHooks.chunk program 1)) = true := by kernel_rfl
theorem part2 : StringIndexHooks.allPassed (StringIndexHooks.firstThree
    (StringIndexHooks.chunk program 2)) = true := by kernel_rfl
theorem part3 : StringIndexHooks.allPassed (StringIndexHooks.firstThree
    (StringIndexHooks.chunk program 3)) = true := by kernel_rfl
theorem part4 : StringIndexHooks.allPassed (StringIndexHooks.firstThree
    (StringIndexHooks.chunk program 4)) = true := by kernel_rfl
theorem part5 : StringIndexHooks.allPassed (StringIndexHooks.firstThree
    (StringIndexHooks.chunk program 5)) = true := by kernel_rfl
theorem part6 : StringIndexHooks.allPassed (StringIndexHooks.firstThree
    (StringIndexHooks.chunk program 6)) = true := by kernel_rfl
theorem part7 : StringIndexHooks.allPassed (StringIndexHooks.firstThree
    (StringIndexHooks.chunk program 7)) = true := by kernel_rfl
theorem done : StringIndexHooks.allPassed (StringIndexHooks.chunk program 8) = true :=
  by kernel_rfl
theorem evaluated : StringIndexHooks.check program = true :=
  StringIndexHooks.checked ready part0 part1 part2 part3 part4 part5 part6 part7 done
theorem proved : ∀ strict, StringIndexHooks.Pass strict (script strict raw) :=
  fun strict => StringIndexHooks.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
