import Test262FunctionNameBindingRead

/-! Parse the expanded text, including the assertion inside a declaration eval. The parameter case takes its expectation from the calling Script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Pair Checked checked title Created created)

def generate (k : Site) (data : Option Assertion) (q : Text) (x : Sample) : Option (Form × Assertion) := do
  let body ← FunctionNameFor.source q x.code
  let ts ← scanned body
  match data with
  | some a => return (← parameterBody k ts,a)
  | none => varBody k ts

def Parsed (k : Site) (data : Option Assertion) (ts : Tokens) (f : Form) (a : Assertion) :=
  match data with
  | some expected => parameterBody k ts = some f ∧ expected = a
  | none => varBody k ts = some (f,a)

def Expanded (k : Site) (data : Option Assertion) (q : Text) (x : Sample) (f : Form) (a : Assertion) :=
  ∃ t body ts, FunctionNameFor.cut q = some t ∧ q = t.expand FunctionNameFor.placeholder ∧
    body = t.expand x.code ∧ scanned body = some ts ∧ Parsed k data ts f a

theorem expanded {k data q x f a} (ok : generate k data q x = some (f,a)) :
    Expanded k data q x f a := by
  obtain ⟨body,built,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ts,read,parsed⟩ := Assign.bind_some_iff.mp more
  obtain ⟨t,cut,parts,prepared⟩ := FunctionNameFor.substituted built
  refine ⟨t,body,ts,cut,parts,prepared,read,?_⟩
  cases data with
  | none => exact parsed
  | some e =>
    obtain ⟨g,found,eq⟩ := Assign.bind_some_iff.mp parsed
    cases eq
    exact ⟨found,rfl⟩

end JsProof.Test262.FunctionNameBinding
