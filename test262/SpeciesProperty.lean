namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × SpeciesProperties.Program × Nat × Nat := speciesPropertySnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : AccessorScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    AccessorScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : AccessorScan.first proposal.1 = proposal.2.2.1 :=
  AccessorScan.first_width width start
theorem right : AccessorScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  AccessorScan.second_offset width suffix continuation
theorem joined : ArrayScan.combine body proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : AccessorScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  AccessorScan.lex_stages splitText left right joined
theorem parse : SpeciesProperties.parse tokens = some program := by kernel_rfl
theorem evaluated : SpeciesProperties.check program = true := by kernel_rfl
theorem proved : ∀ strict, SpeciesProperties.Pass strict (script strict raw) :=
  SpeciesProperties.pass_cut bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    ∃ a b, Accepted JsProof.Flow.Linear.machine w (AccessorScan.lexCut a b)
      SpeciesProperties.parse strict (script strict raw) (SpeciesPropertyVM.CallbackCase strict) :=
  fun strict _ w =>
    (SpeciesPropertyVM.callback_file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
