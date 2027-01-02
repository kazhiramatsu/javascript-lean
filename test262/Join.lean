namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × List JoinScripts.Statement × JoinScripts.Realm × Nat × Nat := joinSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def checkpoint := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : ArrayLines.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    ArrayLines.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : ArrayLines.first proposal.1 = proposal.2.2.1 :=
  ArrayLines.first_width width start
theorem right : ArrayLines.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  ArrayLines.second_offset width suffix continuation
theorem joined : ArrayScan.combine body proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : ArrayLines.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  ArrayLines.lex_stages splitText left right joined
theorem parse : JoinScripts.parse tokens = some program := by kernel_rfl
theorem witness : JoinScripts.admitted program = true :=
  by kernel_rfl
theorem prefixRun :
    JoinScripts.execute JoinScripts.initial (JoinScripts.before program) = some checkpoint :=
  by kernel_rfl
theorem suffixRun :
    (JoinScripts.execute checkpoint (JoinScripts.after program)).isSome = true := by kernel_rfl
theorem evaluated : JoinScripts.check program = true :=
  JoinScripts.checked_parts witness prefixRun suffixRun
theorem proved : ∀ strict, JoinScripts.Pass strict (script strict raw) :=
  JoinScripts.pass_cut bind comment lex parse (by intro e; cases e) evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    ∃ a b, Accepted JsProof.Flow.Linear.machine w (ArrayLines.lexCut a b)
      JoinScripts.parse strict (script strict raw) ArrayJoinVM.Checked :=
  fun strict _ w =>
    (ArrayJoinVM.file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
