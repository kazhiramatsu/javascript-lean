namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpGroupOrder.Program × RegExpGroupOrder.MatchImage × RegExpGroupOrder.Checkpoint × Nat × Nat := regExpGroupOrderSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def found := proposal.2.2.2.2.2.2.1
def point := proposal.2.2.2.2.2.2.2.1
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
theorem parse : RegExpGroupOrder.parse tokens = some program := by kernel_rfl
def state := RegExpGroupOrder.resumeAt program point
theorem matched : RegExpGroupOrder.matched program.first = some (RegExpGroupOrder.recover found) := by kernel_rfl
theorem listed : RegExpGroupOrder.afterMatch program found = some state := by kernel_rfl
theorem captured : RegExpGroupOrder.setup program = some state :=
  (RegExpGroupOrder.setup_eq (p := program) matched).trans listed
theorem completed : (RegExpGroupOrder.finish program state).isSome = true := by kernel_rfl
theorem evaluated : RegExpGroupOrder.check program = true :=
  RegExpGroupOrder.replay program point captured completed
theorem proved : ∀ strict, RegExpGroupOrder.Pass strict (script strict raw) :=
  fun strict => RegExpGroupOrder.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
