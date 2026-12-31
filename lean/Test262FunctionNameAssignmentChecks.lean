import Test262FunctionNameAssignmentRead

/-! The includes test uses the actual code units. Only the grouped branch may receive an arrow expression as the logical right operand. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

def includesArrow : Text → Bool
  | [] => false
  | 61::62::_ => true
  | _::s => includesArrow s

def arrow : Form → Bool
  | ⟨.arrow,_⟩ | ⟨.asyncArrow,_⟩ => true
  | _ => false

abbrev Body := Sample → List Script
def Assignment.bodies (a : Assignment) : Body := fun x =>
  [a.base,a.paren,if includesArrow x.code then a.arrowRight else a.plainRight,
   a.properties,a.reused]

inductive Calls (x : Sample) (f : Form) : List Script → Prop where
  | done : Calls x f []
  | more : Ran x f q → Calls x f qs → Calls x f (q::qs)

def accepted (body : Body) (x : Sample) :=
  match FunctionNameFor.compile x.code with
  | none => false
  | some f => decide (includesArrow x.code = arrow f) && (body x).all (evaluate x f)

def Executed (body : Body) (x : Sample) :=
  ∃ f, FunctionNameFor.compile x.code = some f ∧ includesArrow x.code = arrow f ∧
    Calls x f (body x)

theorem sequence {x f qs} (ok : List.all qs (evaluate x f) = true) : Calls x f qs := by
  induction qs with
  | nil => exact .done
  | cons q qs ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (ran h) (ih t)

theorem executed {body x} (ok : accepted body x = true) : Executed body x := by
  unfold accepted at ok
  split at ok
  · cases ok
  next f hit =>
    obtain ⟨g,seen⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨_,hit,of_decide_eq_true g,sequence seen⟩

end JsProof.Test262.FunctionNameAssignment
