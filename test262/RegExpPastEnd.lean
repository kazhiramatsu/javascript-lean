namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpPastEnd.Program × List JsProof.Values.Number × Nat × Nat := regExpPastEndSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def numbers := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpPastEndScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpPastEndScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpPastEndScan.first proposal.1 = proposal.2.2.1 :=
  RegExpPastEndScan.first_width width start
theorem right : RegExpPastEndScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpPastEndScan.second_offset width suffix continuation
theorem joined : RegExpPastEndScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpPastEndScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpPastEndScan.lex_stages splitText left right joined
theorem parse : RegExpPastEnd.parse tokens = some program := by kernel_rfl
theorem built : RegExpPastEnd.values RegExpPastEnd.power program.indices = some numbers := by kernel_rfl
theorem small : decide (numbers.length ≤ JsProof.Objects.Arrays.maxLength) = true := by kernel_rfl
theorem diagnostics : program.data.ok = true := by kernel_rfl
def x1 := numbers.headD .nan
def tail1 := numbers.drop 1
theorem head1 : RegExpPastEnd.suitable program.data.subject x1 = true := by kernel_rfl
def x2 := tail1.headD .nan
def tail2 := tail1.drop 1
theorem head2 : RegExpPastEnd.suitable program.data.subject x2 = true := by kernel_rfl
def x3 := tail2.headD .nan
def tail3 := tail2.drop 1
theorem head3 : RegExpPastEnd.suitable program.data.subject x3 = true := by kernel_rfl
def x4 := tail3.headD .nan
def tail4 := tail3.drop 1
theorem head4 : RegExpPastEnd.suitable program.data.subject x4 = true := by kernel_rfl
def x5 := tail4.headD .nan
def tail5 := tail4.drop 1
theorem head5 : RegExpPastEnd.suitable program.data.subject x5 = true := by kernel_rfl
def x6 := tail5.headD .nan
def tail6 := tail5.drop 1
theorem head6 : RegExpPastEnd.suitable program.data.subject x6 = true := by kernel_rfl
def x7 := tail6.headD .nan
def tail7 := tail6.drop 1
theorem head7 : RegExpPastEnd.suitable program.data.subject x7 = true := by kernel_rfl
def x8 := tail7.headD .nan
def tail8 := tail7.drop 1
theorem head8 : RegExpPastEnd.suitable program.data.subject x8 = true := by kernel_rfl
def x9 := tail8.headD .nan
def tail9 := tail8.drop 1
theorem head9 : RegExpPastEnd.suitable program.data.subject x9 = true := by kernel_rfl
def x10 := tail9.headD .nan
def tail10 := tail9.drop 1
theorem head10 : RegExpPastEnd.suitable program.data.subject x10 = true := by kernel_rfl
def x11 := tail10.headD .nan
def tail11 := tail10.drop 1
theorem head11 : RegExpPastEnd.suitable program.data.subject x11 = true := by kernel_rfl
theorem tail : tail11.all (RegExpPastEnd.suitable program.data.subject) = true := by kernel_rfl
theorem allValues : numbers.all (RegExpPastEnd.suitable program.data.subject) = true :=
    (RegExpPastEnd.extend head1
    (RegExpPastEnd.extend head2
    (RegExpPastEnd.extend head3
    (RegExpPastEnd.extend head4
    (RegExpPastEnd.extend head5
    (RegExpPastEnd.extend head6
    (RegExpPastEnd.extend head7
    (RegExpPastEnd.extend head8
    (RegExpPastEnd.extend head9
    (RegExpPastEnd.extend head10
    (RegExpPastEnd.extend head11
      tail)))))))))))
theorem evaluated : RegExpPastEnd.check program = true :=
  RegExpPastEnd.assemble built diagnostics small allValues
theorem proved : ∀ strict, RegExpPastEnd.Pass strict (script strict raw) :=
  fun strict => RegExpPastEnd.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
