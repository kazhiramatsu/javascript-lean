import Test262IdentifierWalkState

/-!
Install an actual @@unscopables whose x data property is truthy. The ordinary global environment still resolves x. A with environment with the identical binding object would skip x.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierWalk
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V initial)
open Compound.Env (Record)

def on := Objects.Value.primitive (.flag true)
def field (v : V) := blank.put x (varProperty v)
def seeded (v : V) := initial (field v)
def allocated (v : V) := ((seeded v).allocate (literal on)).2
def hidden (v : V) := (allocated v).setNode 2 ((field v).put mask (.fresh (.object 3)))

def Unscopables (strict : Bool) (v : V) :=
  let c := context strict "x"
  let t := hidden v
  GlobalVar.Introduced 2 strict (initial blank) x (seeded .undef) ∧
  GlobalVar.Placed 2 GlobalTop.absent strict (seeded .undef) x v (seeded v) ∧
  (seeded v).node 3 = none ∧ (allocated v).node 3 = some (literal on) ∧
  Objects.Set GlobalTop.absent (allocated v) 2 mask (.object 3) self 4 (.normal true,t) ∧
  lookup strict "x" t v ∧
  Get GlobalTop.absent t 2 mask self 4 (.normal (.object 3),t) ∧
  Get GlobalTop.absent t 3 x (.object 3) 4 (.normal on,t) ∧
  Compound.Env.Resolves c t [.object 2 true] (.normal none,t)

theorem hidden_only_in_with (strict : Bool) (v : V) : Unscopables strict v :=
  ⟨GlobalVar.introduced rfl _,GlobalVar.placed _ rfl _,rfl,rfl,set_iff.mpr rfl,
   ⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,get_iff.mpr rfl,get_iff.mpr rfl,
   Compound.Env.resolve_iff.mp rfl⟩

end JsProof.Test262.IdentifierWalk
