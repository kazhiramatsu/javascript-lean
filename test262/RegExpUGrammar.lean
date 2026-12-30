namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : RegExpTemplateBlocks.Pieces × Option Lex.Tokens × Option Lex.Tokens ×
    Option Lex.Tokens × Option Lex.Tokens × Lex.Tokens × RegExpUGrammar.Program ×
    RegExpTemplateBlocks.Widths :=
  regExpUGrammarSnapshot% "Case0.body"
def cuts := proposal.1
def tokens := proposal.2.2.2.2.2.1
def program := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = cuts.source := by kernel_rfl
theorem widths : cuts.widths = sizes := by kernel_rfl
theorem first : cuts.left sizes = proposal.2.1 := by kernel_rfl
theorem second : cuts.middle sizes = proposal.2.2.1 := by kernel_rfl
theorem third : cuts.right sizes = proposal.2.2.2.1 := by kernel_rfl
theorem fourth : cuts.last sizes = proposal.2.2.2.2.1 := by kernel_rfl
theorem joined : RegExpTemplateBlocks.together proposal.2.1 proposal.2.2.1
    proposal.2.2.2.1 proposal.2.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpTemplateBlocks.lexCut cuts body = .ok tokens :=
  RegExpTemplateBlocks.lex_stages splitText widths first second third fourth joined
theorem parse : RegExpUGrammar.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpUGrammar.check program = true := regExpUGrammarRows% "Case0.body"
theorem proved : ∀ strict, RegExpUGrammar.Pass strict (script strict raw) :=
  fun strict => RegExpUGrammar.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
