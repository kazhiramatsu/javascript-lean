import Test262AnnexConflict

/-!
The local function parameter, fresh eval variable and script-level lexical declaration have distinct introduction points. The two optional Script snapshots are a disjoint projection of the global object. The eval code has no read from either output slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBinding
open AnnexEval (State V Name Home Form Route Literal get bindings)
open AnnexConflict (aliases alternate start Boundary)
open GeneratorMeta (num key str)

def f : Objects.Key × Objects.Descriptor := (key "f",.data .undef true true true)
def other : Objects.Key × Objects.Descriptor := (key "_f",.data .undef true true true)

def localState (form : Form) (x : V) : State :=
  {locals := {main := some x, other := if alternate form then some .undef else none}}

def initialized (home : Home) (form : Form) : State :=
  match home with
  | .caller => localState form .undef
  | .global =>
    let props := match form with
      | .bothLeft => [f,other]
      | .bothRight => [other,f]
      | _ => [f]
    {globals := {properties := props}}

def parameter (x : V) : State := {locals := {main := some x}}

theorem with_parameter (x : V) (form : Form) :
    bindings .absent .caller true form.declarations (parameter x) =
      some (localState form x) := by cases form <;> rfl

theorem empty_caller (form : Form) :
    bindings .absent .caller true form.declarations {} =
      some (localState form .undef) := by cases form <;> rfl

theorem simple_catch (home : Home) (form : Form) :
    bindings .absent home true
      (aliases [⟨.simpleCatch,.f⟩] form.declarations) {} = some (initialized home form) := by
  cases form <;> cases home <;> rfl

theorem before_catch (home form) :
    get (initialized home form) home .f = some .undef := by
  cases form <;> cases home <;> rfl

theorem lexical (home : Home) (form : Form) :
    bindings .absent home true
      (aliases [⟨.scriptLet,.f⟩] form.declarations) {} = some (start home form) :=
  AnnexConflict.prepared (b := .scriptLet) rfl home form

theorem mutable (form : Form) (x y : V) :
    AnnexEval.write .caller .f y (localState form x) = some (localState form y) := rfl

def twoSlots (second : String) : Objects.Object :=
  {properties := [(key "init",.data .undef true true false),
    (key second,.data .undef true true false)]}

def snapshot (second : String) (x y : V) : Option Objects.Object := do
  let s ← AnnexEval.overwrite (twoSlots second) "init" x
  AnnexEval.overwrite s second y

def complete (second : String) (x y : V) : Objects.Object :=
  {properties := [(key "init",.data x true true false),
    (key second,.data y true true false)]}

theorem stored (x y : V) :
    snapshot "after" x y = some (complete "after" x y) ∧
    snapshot "changed" x y = some (complete "changed" x y) := ⟨rfl,rfl⟩

end JsProof.Test262.AnnexBinding
