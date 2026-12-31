import Test262FunctionNameBindingBindings

/-! The empty property lookup is undefined. IteratorBindingInitialization receives a terminal result on the first step, so it does not invoke return on this iterator. Fresh bindings receive the allocated object once. -/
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

def before (k : Site) (parameter : Bool) : Destructuring.State :=
  let s := start k parameter
  match k with
  | .element => (s.push .acquire).push (.step true)
  | _ => s

def after (k : Site) (parameter : Bool) (f : Form) : Destructuring.State :=
  let s := (before k parameter).allocate (.callable (kind f) (.str (tag k f)))
  {s.push (.write k.name (.obj 1)) with locals := (k.name,some (.obj 1))::s.locals}

theorem bound (k : Site) (parameter : Bool) (f : Form) : Bound k parameter f := by
  refine ⟨created ..,after k parameter f,?_,?_,?_⟩
  · obtain ⟨flavor,label⟩ := f
    cases k <;> cases label <;> rfl
  · cases k <;> rfl
  · cases k <;> rfl

theorem missing_argument (s : Destructuring.State) :
    (Destructuring.readItem true (.array [])).run s =
      some (.ok (.undef,.done),s.push (.step true)) := rfl

theorem nonmissing_skips {x : Destructuring.Value} (provided : x ≠ .undef)
    (target : Destructuring.Pattern) (expr : Destructuring.Expr) (s : Destructuring.State) :
    (Destructuring.choose target expr x).run s = some (.ok x,s) := by
  cases x <;> first | rfl | exact False.elim (provided rfl)

end JsProof.Test262.FunctionNameBinding
