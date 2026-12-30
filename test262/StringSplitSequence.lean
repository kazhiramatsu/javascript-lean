namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringSplitSequence.Program × (Nat × Nat) ×
    StringSplitSequence.Prefix × List WorldReplay.Delta ×
    List (List RegExpNumberSplit.Mark) := stringSplitSequenceSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.1
def nodes := proposal.2.2.2.2.2.2.2.1
def deltas := proposal.2.2.2.2.2.2.2.2.1
def traces := proposal.2.2.2.2.2.2.2.2.2
open StringSplitSequence.Window

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpDelimiterScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpDelimiterScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpDelimiterScan.first proposal.1 = proposal.2.2.1 :=
  RegExpDelimiterScan.first_width width start
theorem right : RegExpDelimiterScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpDelimiterScan.second_offset width suffix continuation
theorem joined : RegExpDelimiterScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpDelimiterScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpDelimiterScan.lex_stages splitText left right joined
theorem parse : StringSplitSequence.parse tokens = some program := by kernel_rfl
theorem first : StringSplitSequence.beginScript program.first = some (StringSplitSequence.resumeAt nodes) := by kernel_rfl
theorem step0 : StringSplitSequence.Block nodes program.rest deltas 0 := by
  unfold StringSplitSequence.Block WorldReplay.Step
  kernel_rfl
theorem step1 : StringSplitSequence.Block nodes program.rest deltas 1 := by
  unfold StringSplitSequence.Block WorldReplay.Step
  kernel_rfl
theorem step2 : StringSplitSequence.Block nodes program.rest deltas 2 := by
  unfold StringSplitSequence.Block WorldReplay.Step
  kernel_rfl
def stage3 := task nodes program.rest deltas 3
def points3 := (traces.drop 3).headD []
theorem move3_0 : advance stage3 points3 0 = current stage3 points3 1 := by kernel_rfl
theorem last3_1 : pending stage3 points3 1 = some stage3.target := by kernel_rfl
theorem last3_0 : pending stage3 points3 0 = some stage3.target :=
  previous move3_0 last3_1
theorem step3 : StringSplitSequence.Block nodes program.rest deltas 3 :=
  complete last3_0
theorem step4 : StringSplitSequence.Block nodes program.rest deltas 4 := by
  unfold StringSplitSequence.Block WorldReplay.Step
  kernel_rfl
theorem step5 : StringSplitSequence.Block nodes program.rest deltas 5 := by
  unfold StringSplitSequence.Block WorldReplay.Step
  kernel_rfl
def stage6 := task nodes program.rest deltas 6
def points6 := (traces.drop 6).headD []
theorem move6_0 : advance stage6 points6 0 = current stage6 points6 1 := by kernel_rfl
theorem move6_1 : advance stage6 points6 1 = current stage6 points6 2 := by kernel_rfl
theorem move6_2 : advance stage6 points6 2 = current stage6 points6 3 := by kernel_rfl
theorem move6_3 : advance stage6 points6 3 = current stage6 points6 4 := by kernel_rfl
theorem move6_4 : advance stage6 points6 4 = current stage6 points6 5 := by kernel_rfl
theorem move6_5 : advance stage6 points6 5 = current stage6 points6 6 := by kernel_rfl
theorem move6_6 : advance stage6 points6 6 = current stage6 points6 7 := by kernel_rfl
theorem move6_7 : advance stage6 points6 7 = current stage6 points6 8 := by kernel_rfl
theorem last6_8 : pending stage6 points6 8 = some stage6.target := by kernel_rfl
theorem last6_7 : pending stage6 points6 7 = some stage6.target :=
  previous move6_7 last6_8
theorem last6_6 : pending stage6 points6 6 = some stage6.target :=
  previous move6_6 last6_7
theorem last6_5 : pending stage6 points6 5 = some stage6.target :=
  previous move6_5 last6_6
theorem last6_4 : pending stage6 points6 4 = some stage6.target :=
  previous move6_4 last6_5
theorem last6_3 : pending stage6 points6 3 = some stage6.target :=
  previous move6_3 last6_4
theorem last6_2 : pending stage6 points6 2 = some stage6.target :=
  previous move6_2 last6_3
theorem last6_1 : pending stage6 points6 1 = some stage6.target :=
  previous move6_1 last6_2
theorem last6_0 : pending stage6 points6 0 = some stage6.target :=
  previous move6_0 last6_1
theorem step6 : StringSplitSequence.Block nodes program.rest deltas 6 :=
  complete last6_0
theorem done7 : StringSplitSequence.Pending nodes program.rest deltas 7 := by
  unfold StringSplitSequence.Pending WorldReplay.Pending
  kernel_rfl
theorem done6 : StringSplitSequence.Pending nodes program.rest deltas 6 :=
  StringSplitSequence.resume step6 done7
theorem done5 : StringSplitSequence.Pending nodes program.rest deltas 5 :=
  StringSplitSequence.resume step5 done6
theorem done4 : StringSplitSequence.Pending nodes program.rest deltas 4 :=
  StringSplitSequence.resume step4 done5
theorem done3 : StringSplitSequence.Pending nodes program.rest deltas 3 :=
  StringSplitSequence.resume step3 done4
theorem done2 : StringSplitSequence.Pending nodes program.rest deltas 2 :=
  StringSplitSequence.resume step2 done3
theorem done1 : StringSplitSequence.Pending nodes program.rest deltas 1 :=
  StringSplitSequence.resume step1 done2
theorem done0 : StringSplitSequence.Pending nodes program.rest deltas 0 :=
  StringSplitSequence.resume step0 done1
theorem evaluated : StringSplitSequence.check program = true :=
  StringSplitSequence.checked first done0
theorem proved : ∀ strict, StringSplitSequence.Pass strict (script strict raw) :=
  fun strict => StringSplitSequence.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
