namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpNamedIterator.Program × RegExpNamedIterator.Points × Nat × Nat := regExpNamedIteratorSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def delta := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpArrowScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpArrowScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpArrowScan.first proposal.1 = proposal.2.2.1 :=
  RegExpArrowScan.first_width width start
theorem right : RegExpArrowScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpArrowScan.second_offset width suffix continuation
theorem joined : RegExpArrowScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpArrowScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpArrowScan.lex_stages splitText left right joined
theorem parse : RegExpNamedIterator.parse tokens = some program := by kernel_rfl
theorem nonempty : program.rows.isEmpty = false := by kernel_rfl
theorem init : RegExpNamedIterator.setup program.names = some (RegExpNamedIterator.base program) :=
  by kernel_rfl
def outer := RegExpNamedIterator.base program
def resumed := RegExpNamedIterator.resume outer delta.midway
def first := delta.first.map (RegExpNamedIterator.restore outer)
def second := delta.second.map (RegExpNamedIterator.restore resumed)
theorem beginFirst : RegExpNamedIterator.openCall program.names outer program.rows =
    some first := by kernel_rfl
theorem endFirst : RegExpNamedIterator.closeCall outer first = some resumed := by kernel_rfl
theorem beginSecond : RegExpNamedIterator.openCall program.names resumed (program.rows.drop 1) =
    some second := by kernel_rfl
theorem remaining : ((RegExpNamedIterator.closeCall resumed second).bind fun u =>
    RegExpNamedIterator.run program.names u ((program.rows.drop 1).drop 1)).isSome =
    true := by kernel_rfl
theorem evaluated : RegExpNamedIterator.check program = true :=
  RegExpNamedIterator.staged nonempty init beginFirst endFirst beginSecond remaining
theorem proved : ∀ strict, RegExpNamedIterator.Pass strict (script strict raw) :=
  fun strict => RegExpNamedIterator.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
