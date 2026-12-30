namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpForcedIndex.Program × Nat × Nat := regExpForcedIndexSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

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
theorem parse : RegExpForcedIndex.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpForcedIndex.check program = true := by kernel_rfl
theorem initialPower : program.initialExponent = 54 := by kernel_rfl
theorem observedPower : program.expectedExponent = 53 := by kernel_rfl
theorem engineBoundary (engine : JsProof.Objects.Compound.Power.Engine)
    (ok : RegExpForcedIndex.premised program engine) :
    JsProof.Objects.RegExpExec.index program.values.subject false
      (engine (.ofNat 2) (.ofNat 54)) = engine (.ofNat 2) (.ofNat 53) := by
  have boundary := RegExpForcedIndex.at_limit (RegExpForcedIndex.verified evaluated)
    initialPower observedPower engine ok
  rw [initialPower,observedPower] at boundary
  exact boundary

theorem proved : ∀ strict, RegExpForcedIndex.Pass strict (script strict raw) :=
  fun strict => RegExpForcedIndex.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
