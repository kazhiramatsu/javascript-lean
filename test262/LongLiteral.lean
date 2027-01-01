namespace Case0

open BinaryScript.LongLiteral

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def tail := include_str "Case0.suffix"
def proposal : Prefix × Prefix × BinaryScript.Tokens × String × BinaryScript.Expr :=
  longLiteralSnapshot% "Case0"
def first := proposal.1
def second := proposal.2.1
def lastTokens := proposal.2.2.1
def variableName := proposal.2.2.2.1
def message := proposal.2.2.2.2

LITERAL_PIECES
def payload := LITERAL_BODY
theorem plain : Plain payload := LITERAL_PROOF

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem rebuild : body = splice first payload (splice second payload tail) := by kernel_rfl
theorem front : Verified first := by unfold Verified; kernel_rfl
theorem middle : Verified second := by unfold Verified; kernel_rfl
theorem suffix : BinaryScript.lexAll tail = .ok lastTokens := by kernel_rfl
theorem sloppy : Parses false first second lastTokens variableName message := by
  unfold Parses
  kernel_rfl
theorem strict : Parses true first second lastTokens variableName message := by
  unfold Parses
  kernel_rfl

theorem proved : ∀ mode, BinaryScript.Pass mode (script mode raw)
  | false => BinaryScript.LongLiteral.pass bind comment rebuild front middle plain suffix sloppy
  | true => BinaryScript.LongLiteral.pass bind comment rebuild front middle plain suffix strict

theorem composed : ∀ mode, BinaryComposition.Pass mode (script mode raw) :=
  BinaryComposition.promote proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
