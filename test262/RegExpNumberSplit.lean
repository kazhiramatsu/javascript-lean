namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpNumberSplit.Program × RegExpNumberSplit.Checkpoint × List RegExpNumberSplit.Mark × Nat × Nat := regExpNumberSplitSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def converted := proposal.2.2.2.2.2.2.1
def marks := proposal.2.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2.2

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
theorem parse : RegExpNumberSplit.parse tokens = some program := by kernel_rfl
theorem step1 : RegExpNumberSplit.format program = some converted := by kernel_rfl
theorem cut0 : RegExpNumberSplit.advance program converted marks 0 =
    RegExpNumberSplit.before program converted marks 1 := by kernel_rfl
theorem cut1 : RegExpNumberSplit.advance program converted marks 1 =
    RegExpNumberSplit.before program converted marks 2 := by kernel_rfl
theorem cut2 : RegExpNumberSplit.advance program converted marks 2 =
    RegExpNumberSplit.before program converted marks 3 := by kernel_rfl
theorem cut3 : RegExpNumberSplit.advance program converted marks 3 =
    RegExpNumberSplit.before program converted marks 4 := by kernel_rfl
theorem cut4 : RegExpNumberSplit.advance program converted marks 4 =
    RegExpNumberSplit.before program converted marks 5 := by kernel_rfl
theorem done : RegExpNumberSplit.remaining program converted marks 5 = some true := by kernel_rfl
theorem evaluated : RegExpNumberSplit.check program = true :=
  RegExpNumberSplit.complete step1 <|
    RegExpNumberSplit.previous cut0 <|
    RegExpNumberSplit.previous cut1 <|
    RegExpNumberSplit.previous cut2 <|
    RegExpNumberSplit.previous cut3 <|
    RegExpNumberSplit.previous cut4 done
theorem proved : ∀ strict, RegExpNumberSplit.Pass strict (script strict raw) :=
  fun strict => RegExpNumberSplit.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
