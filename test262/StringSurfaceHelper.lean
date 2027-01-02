namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringSurfaceHelper.Program × Nat × Nat := stringSurfaceHelperSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : StringCreationScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    StringCreationScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : StringCreationScan.first proposal.1 = proposal.2.2.1 :=
  StringCreationScan.first_width width start
theorem right : StringCreationScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  StringCreationScan.second_offset width suffix continuation
theorem joined : StringCreationScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : StringCreationScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  StringCreationScan.lex_stages splitText left right joined
theorem parse : StringSurfaceHelper.parse tokens = some program := by kernel_rfl
theorem evaluated : StringSurfaceHelper.check program = true := by kernel_rfl
theorem proved : ∀ strict, StringSurfaceHelper.Pass strict (script strict raw) :=
  fun strict => StringSurfaceHelper.pass_cut (strict := strict) bind comment lex parse evaluated

theorem composed : ∀ strict, StringSurface.SurfaceFlow.Pass true strict (script strict raw) :=
  fun mode => StringSurface.SurfaceFlow.helper_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
