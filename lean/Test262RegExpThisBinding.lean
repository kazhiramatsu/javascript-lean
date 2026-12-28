import Test262RegExpArguments
import ObjectCallbackFrames

/-! A replacement call supplies undefined in both modes. Ordinary
function entry binds it to the realm's global this value only in
non-strict code. No primitive receiver requires boxing here. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpThis
open Objects
open RegExpCallback (Action Reply)
open RegExpClosures (write localVar read_back)
open RegExpIterator (globalId)
open StringScripts (State World)
open ArrayCallback (bindThis BindsThis bindThis_iff)

def noBox : Assign.Boxing State := fun _ _ => none

def capture (strict : Bool) (name : String) : Action := fun h self _ => do
  let (v,t) ← bindThis noBox globalId strict h self
  return (.normal .undef,write t name v)

def Captured (strict : Bool) (name : String) (h : World) (self : Objects.Value) (out : Reply) :=
  ∃ v t, BindsThis noBox globalId h strict self v t ∧
    out = (.normal .undef,write t name v) ∧ localVar out.2 name = some v ∧ out.2.nodes = t.nodes

theorem captured (ok : capture strict name h self args = some out) :
    Captured strict name h self out := by
  rw [capture] at ok
  obtain ⟨⟨v,t⟩,bound,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨v,t,bindThis_iff.mp bound,rfl,read_back _ _ _,rfl⟩

def receiver (strict : Bool) : Objects.Value := if strict then .undef else .object globalId

theorem called (prior : RegExpCallback.Library) (fn : ObjectId) (strict : Bool)
    (name : String) (h : World) (args) :
    (RegExpCallback.install prior fn (capture strict name)).exec.strings.conversion.call
      h (.object fn) .undef args = some (.normal .undef,write h name (receiver strict)) := by
  rw [(RegExpCallback.dispatch _ _ _ _ _ _).2]
  cases strict <;> rfl

theorem distinct (h : World) (name : String) :
    localVar (write h name (receiver true)) name ≠
      localVar (write h name (receiver false)) name := by
  rw [read_back,read_back]
  intro eq
  cases eq

end JsProof.Test262.RegExpThis
