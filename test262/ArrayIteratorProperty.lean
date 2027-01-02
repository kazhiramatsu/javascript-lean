namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × ArrayIteratorProperty.Program × Nat × Nat := arrayIteratorPropertySnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : StringRegExpScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    StringRegExpScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : StringRegExpScan.first proposal.1 = proposal.2.2.1 :=
  StringRegExpScan.first_width width start
theorem right : StringRegExpScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  StringRegExpScan.second_offset width suffix continuation
theorem joined : StringRegExpScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : StringRegExpScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  StringRegExpScan.lex_stages splitText left right joined
theorem parse : ArrayIteratorProperty.parse tokens = some program := by kernel_rfl
theorem evaluated : ArrayIteratorProperty.check program = true := by kernel_rfl
theorem proved : ∀ strict, ArrayIteratorProperty.Pass strict (script strict raw) :=
  fun strict => ArrayIteratorProperty.pass_cut (strict := strict) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    ∃ a b, Accepted JsProof.Flow.Linear.machine w (StringRegExpScan.lexCut a b)
      ArrayIteratorProperty.parse strict (script strict raw) ArrayIteratorVM.Checked :=
  fun strict _ w =>
    (ArrayIteratorVM.property_file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
