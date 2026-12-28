namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option RegExpLiteralRenderingScan.Tokens × Option RegExpLiteralRenderingScan.Tokens ×
    RegExpLiteralRenderingScan.Tokens × RegExpLiteralRendering.Program × Nat × Nat := regExpLiteralRenderingSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpLiteralRenderingScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpLiteralRenderingScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpLiteralRenderingScan.first proposal.1 = proposal.2.2.1 :=
  RegExpLiteralRenderingScan.first_width width start
theorem right : RegExpLiteralRenderingScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpLiteralRenderingScan.second_offset width suffix continuation
theorem joined : RegExpLiteralRenderingScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpLiteralRenderingScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpLiteralRenderingScan.lex_stages splitText left right joined
theorem parse : RegExpLiteralRendering.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpLiteralRendering.check program = true := by kernel_rfl
theorem diagnostic : ∀ strict, RegExpLiteralRendering.Pass strict (script strict raw) :=
  fun strict => RegExpLiteralRendering.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
