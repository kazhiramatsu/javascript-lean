import Test262DateBooleanPrimitive

/-! Every comparison allocates a fresh Date. A clock supplies an
arbitrary valid reading for each allocation, and the effect-free
conversion leaves its identity and Date slot unchanged. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateBoolean
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateHintRealm (fn symbol)
open Conversion (toStringKey valueOfKey)

structure Row where
  left : Bool
  input : Bool
  expected : Bool
  deriving Lean.ToExpr

def accepted (p : Methods) : List Row → Bool
  | [] => true
  | r :: rs => decide (LooseBoolean.equal true r.input p.text = r.expected) && accepted p rs

abbrev Clock := Nat → Reading

inductive History (p : Methods) (clock : Clock) : Nat → World Unit → List Row → World Unit → Prop where
  | stop : History p clock n w [] w
  | next : DateRealm.Created realm w (.finite (clock n).milliseconds) i u →
      ConversionPath p u.heap i →
      LooseBoolean.Steps (operations p) symbol u.heap i r.left r.input
        (.normal r.expected,u.heap) →
      History p clock (n+1) u rs t → History p clock n w (r::rs) t

theorem runs {p rs w} (h : Ready w) (ok : accepted p rs = true) (clock : Clock) (n : Nat) :
    ∃ t, History p clock n w rs t ∧ w.extendsHeap t ∧ Ready t := by
  induction rs generalizing w n with
  | nil => exact ⟨w,.stop,⟨rfl,fun _ _ hit => ⟨hit,rfl⟩⟩,h⟩
  | cons r rs ih =>
    rw [accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,u,a⟩ := DateRealm.create h.base (clock n).valid
    have active := h.keep a.extendsOld
    have primitive := path active a.holds p
    have call := same_result (w:=u) p primitive r.input r.left
    rw [ok.1] at call
    obtain ⟨t,rest,frame,post⟩ := ih active ok.2 (n+1)
    exact ⟨t,.next a primitive call rest,World.append a.extendsOld frame,post⟩

end JsProof.Test262.DateBoolean
