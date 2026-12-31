import Test262FunctionNameBindingInit

/-! Both strict and non-strict eval declarations share the default expression's effects. Their environment records are kept distinct. Parameter calls additionally consume a formal from the argument list. -/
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

def interval : ScopeEval.Interval := [[],[]]

def Argument (k : Site) : Prop :=
  let s : Destructuring.State := {}
  match k with
  | .parameter =>
    (Destructuring.readItem true (.array [])).run s =
      some (Except.ok (subject k,Destructuring.Cursor.done),s.push (.step true))
  | _ =>
    (Destructuring.readItem true (.array [.obj 0])).run s =
      some (Except.ok (subject k,Destructuring.Cursor.array []),s.push (.step true))

theorem argument (k : Site) : Argument k := by
  cases k <;> rfl

def Transferred (strict parameter : Bool) (k : Site) (f : Form) :=
  Bound k parameter f ∧
  if parameter then Argument k
  else ScopeEval.Instantiated strict interval k.name (if strict then .isolated else .caller)

theorem transferred (strict parameter : Bool) (k : Site) (f : Form) :
    Transferred strict parameter k f := by
  refine ⟨bound ..,?_⟩
  cases parameter with
  | true => exact argument k
  | false =>
    cases strict
    · exact ScopeEval.instantiated false interval k.name
    · exact ScopeEval.instantiated true interval k.name

end JsProof.Test262.FunctionNameBinding
