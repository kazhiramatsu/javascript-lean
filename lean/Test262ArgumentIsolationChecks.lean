import Test262ArgumentIsolationQueries

/-! Keep the ordered trace of calls which actually reach direct eval. Uncalled closures and discarded completion values cannot invent or hide an input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

def sequence (f : Routine) : List Assertion → Option (List Text)
  | [] => some []
  | a::as => do return (← examine f a) ++ (← sequence f as)

inductive CheckedAll (f : Routine) : List Assertion → List Text → Prop
  | done : CheckedAll f [] []
  | next {a as head tail} : Checked f a head → CheckedAll f as tail → CheckedAll f (a::as) (head ++ tail)

theorem checked_all {f as inputs} (ok : sequence f as = some inputs) : CheckedAll f as inputs := by
  induction as generalizing inputs with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    rw [sequence] at ok
    obtain ⟨head,a,r⟩ := unpack ok
    obtain ⟨tail,b,r⟩ := unpack r
    cases r
    exact .next (checked a) (ih b)

structure Definition where
  name : String
  upper : Bool
  routine : Routine
  tests : List Assertion
  deriving Lean.ToExpr

structure Summary where
  name : String
  upper : Bool
  inputs : List Text
  deriving Lean.ToExpr

def summarize (d : Definition) : Option Summary := do
  let inputs ← sequence d.routine d.tests
  return ⟨d.name,d.upper,inputs⟩

def Summarized (d : Definition) (s : Summary) :=
  s.name = d.name ∧ s.upper = d.upper ∧ CheckedAll d.routine d.tests s.inputs

theorem summarized {d s} (ok : summarize d = some s) : Summarized d s := by
  unfold summarize at ok
  obtain ⟨raw,h,k⟩ := unpack ok
  cases k
  exact ⟨rfl,rfl,checked_all h⟩

def distinct : List Summary → Bool
  | [] => true
  | s::ss => !(ss.any fun x => s.name == x.name || (s.upper && x.upper)) && distinct ss

def live : List Summary → List Text
  | [] => []
  | s::ss => s.inputs ++ live ss

end JsProof.Test262.ArgumentIsolation
