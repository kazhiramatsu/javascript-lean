namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringPatternMatch.Program × (Nat × Nat) × List StringPatternValues.Parts.Mark := stringPatternMatchSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.1
def marks := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpScan.first proposal.1 = proposal.2.2.1 :=
  RegExpScan.first_width width start
theorem right : RegExpScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpScan.second_offset width suffix continuation
theorem joined : RegExpScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpScan.lex_stages splitText left right joined
theorem parse : StringPatternMatch.parse tokens = some program := by kernel_rfl
theorem ready : StringPatternMatch.Cuts.ready program = true := by kernel_rfl
theorem setup : StringPatternMatch.prepare program.subject program.entries =
    some (StringPatternMatch.Cuts.frame program,StringPatternValues.Parts.point StringPattern.initial marks 0) :=
  by kernel_rfl
theorem firstTask : (StringPatternValues.Parts.mark marks 0).task = .sequence program.operations :=
  by kernel_rfl
theorem cut0 : StringPatternMatch.Cuts.Piece program marks 0 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut1 : StringPatternMatch.Cuts.Piece program marks 1 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut2 : StringPatternMatch.Cuts.Piece program marks 2 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut3 : StringPatternMatch.Cuts.Piece program marks 3 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut4 : StringPatternMatch.Cuts.Piece program marks 4 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut5 : StringPatternMatch.Cuts.Piece program marks 5 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut6 : StringPatternMatch.Cuts.Piece program marks 6 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut7 : StringPatternMatch.Cuts.Piece program marks 7 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut8 : StringPatternMatch.Cuts.Piece program marks 8 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut9 : StringPatternMatch.Cuts.Piece program marks 9 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut10 : StringPatternMatch.Cuts.Piece program marks 10 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut11 : StringPatternMatch.Cuts.Piece program marks 11 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut12 : StringPatternMatch.Cuts.Piece program marks 12 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut13 : StringPatternMatch.Cuts.Piece program marks 13 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut14 : StringPatternMatch.Cuts.Piece program marks 14 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem cut15 : StringPatternMatch.Cuts.Piece program marks 15 := by
  unfold StringPatternMatch.Cuts.Piece StringPatternValues.Parts.Part
  kernel_rfl
theorem endTask : (StringPatternValues.Parts.mark marks 16).task = .sequence [] := by kernel_rfl
theorem evaluated : StringPatternMatch.check program = true :=
  StringPatternMatch.Cuts.checked ready setup firstTask
    cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13 cut14 cut15 endTask
theorem proved : ∀ strict, StringPatternMatch.Pass strict (script strict raw) :=
  fun strict => StringPatternMatch.pass_cut (strict := strict) bind comment lex parse evaluated

theorem composed : ∀ strict, StringPatternMatch.MatchFlow.CheckedPass strict (script strict raw) :=
  fun strict => StringPatternMatch.MatchFlow.checked_pass (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
