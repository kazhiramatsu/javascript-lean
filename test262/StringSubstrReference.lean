namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringSubstrReference.Program × Nat × Nat := stringSubstrReferenceSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : StringSubstrScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    StringSubstrScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : StringSubstrScan.first proposal.1 = proposal.2.2.1 :=
  StringSubstrScan.first_width width start
theorem right : StringSubstrScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  StringSubstrScan.second_offset width suffix continuation
theorem joined : StringSubstrScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : StringSubstrScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  StringSubstrScan.lex_stages splitText left right joined
theorem parse : StringSubstrReference.parse tokens = some program := by kernel_rfl
theorem evaluated : StringSubstrReference.check program = true := by
  apply StringSubstrReference.check_batch
  · kernel_rfl
  repeat
    apply StringSubstrReference.Accepted.cons
    · kernel_rfl
    · kernel_rfl
  exact .nil
theorem proved : ∀ strict, StringSubstrReference.Pass strict (script strict raw) :=
  fun strict => StringSubstrReference.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
