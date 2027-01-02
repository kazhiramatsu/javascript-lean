namespace Case0
def header := include_str "Case0.header"
def first := include_str "Case0.first"
def last := include_str "Case0.last"
def form := Unicode.Proposal.form (unicodeSnapshot% "Case0.body")
SEGMENTS
def proposal : Unicode.Proposal := ⟨form, RUNS⟩
def body := first ++ (TEXT ++ last)
def raw := header ++ body

theorem start : first = Unicode.opening form := by kernel_rfl
theorem stop : last = Unicode.closing form := by kernel_rfl
theorem trivia : headerOK header = true := by kernel_rfl
theorem expanded : body = proposal.text :=
  Unicode.frame start PROOF stop
theorem valid : proposal.ok = true := by kernel_rfl
theorem proved : ∀ strict, Unicode.Pass strict (script strict raw) :=
  Unicode.pass rfl trivia expanded valid
open JsProof.JSCert.Registered in
theorem composed : ∀ strict, UnicodeEnv.Script strict (script strict raw) :=
  fun strict => UnicodeEnv.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
