namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Source.Tokens × List ArrayAssignments.Statement :=
  assignArraySnapshot% "Case0.body"
def tokens := proposal.2.2.1
def program := proposal.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem ascii : (JsProof.bytes body).all (fun c => c.toNat < 128) = true := by kernel_rfl
theorem clean : Assignments.stripComments body = some proposal.1 := by kernel_rfl
theorem rewrite : Arrow.prepare proposal.1 = some proposal.2.1 := by kernel_rfl
theorem scan : Source.lexAll proposal.2.1 = .ok tokens := by kernel_rfl
theorem arrows : tokens.all Arrow.adjacent = true := by kernel_rfl
theorem throws : Assignments.sameLine tokens = true := by kernel_rfl
theorem lines : ArrayAssignments.boundaries tokens = true := by kernel_rfl
theorem lex : ArrayAssignments.lexAll body = .ok tokens :=
  ArrayAssignments.lex_stages (Assignments.lex_stages ascii clean rewrite scan arrows throws) lines
theorem parse : ArrayAssignments.parse tokens = some program := by kernel_rfl
theorem evaluated : ArrayAssignments.check program = true := by kernel_rfl
theorem proved : ∀ strict, ArrayAssignments.Pass strict (script strict raw) :=
  ArrayAssignments.pass bind comment lex parse (by intro e; cases e) evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ArrayAssignments.lexAll ArrayAssignments.parse strict (script strict raw)
      ArrayTransfer.Checked :=
  fun strict _ w =>
    (ArrayTransfer.file (sys := JsProof.Flow.Linear.machine) (first := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
