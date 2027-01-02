namespace Case0

def header := include_str "Case0.header"
def body := include_str "Case0.body"
def raw := header ++ body
def proposal : ArrayFlatSpecies.Tokens × ArrayFlatSpecies.Program × ArrayFlatSpecies.Boundary ×
    ArrayFlatSpecies.Boundary × ArrayFlatSpecies.Boundary :=
  arrayFlatSpeciesCompareSnapshot% "Case0.body"

def program := proposal.2.1
def start := proposal.2.2.1
def first := proposal.2.2.2.1
def second := proposal.2.2.2.2

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayFlatSpecies.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayFlatSpecies.parse proposal.1 = some program := by kernel_rfl
theorem entered : ArrayFlatSpecies.enter program = some start := by kernel_rfl
theorem step1 : ArrayFlatSpecies.advance start = some first := by kernel_rfl
theorem step2 : ArrayFlatSpecies.advance first = some second := by kernel_rfl
theorem last : ArrayFlatSpecies.finish program second = true := by kernel_rfl
theorem evaluated : ArrayFlatSpecies.verify .compare program = true :=
  ArrayFlatSpecies.join entered step1 step2 last
theorem proved : ∀ strict, ArrayFlatSpecies.Pass .compare strict (script strict raw) :=
  ArrayFlatSpecies.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ArrayFlatSpecies.Pass .compare strict (script strict raw) ∧
    ArraySegment.Client ArrayFlatSpecies.lexAll ArrayFlatSpecies.parse
      (fun _ => some ArrayFlatSpecies.initial) FlatSpecies.program
      strict (script strict raw) header body program :=
  fun strict => ⟨proved strict,
    ArraySegment.client strict bind comment lex parse
      (FlatSpecies.replay (f := .compare) program evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
