import Test262IteratorRealmResult
import Test262IteratorLive
import ObjectBoundMetadataRules

/-! Extend the two-realm intrinsic projection with each realm's
Function.prototype.call and .bind. The receiver of a borrowed method
can belong to a different realm from that method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorForeign
open Objects
open GeneratorMeta (V key)
open IteratorRealms (Side)
open IteratorTrace (Memory Cell root)
open IteratorPlan (hidden staticRead static_get)
open IteratorShape (functionProto ordinaryFunction)
open BoundProperties (lengthKey nameKey info ascii)

def base := IteratorRealms.initial.nodes.length

def callId : Side → ObjectId
  | .main => base
  | .guest => base + 2

def bindId : Side → ObjectId
  | .main => base + 1
  | .guest => base + 3

def functionObject (r : Side) : Object := {prototype := some (r.atId functionProto)}

def proto (r : Side) : Object := {prototype := some (r.atId root),properties :=
  [(key "call",hidden (callId r)),(key "bind",hidden (bindId r))]}

def named (r : Side) (name : String) : Object := {functionObject r with properties :=
  [(lengthKey,info (.primitive (.number (.ofNat 0)))),(nameKey,info (.primitive (.text (ascii name))))]}

def equip (h : Memory) (r : Side) : Memory :=
  let h := h.setNode (r.atId functionProto) (proto r)
  let h := h.setNode (r.atId IteratorTrace.nextFn) (named r "next")
  let h := h.setNode (r.atId IteratorTrace.returnFn) (named r "return")
  let h := h.setNode (r.atId IteratorFrom.nextFn) (named r "next")
  h.setNode (r.atId IteratorFrom.returnFn) (named r "return")

def home : Memory :=
  let h := equip (equip IteratorRealms.initial .main) .guest
  {h with nodes := h.nodes ++ [ordinaryFunction,ordinaryFunction,
    functionObject .guest,functionObject .guest]}

def access (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  decide (staticRead h i k = some v)

def Read (h : Memory) (i : ObjectId) (k : Key) (v : V) := ∀ ops : Calls Cell,
  Get ops h i k (.object i) h.nodes.length (.normal v,h)

theorem read {h i k v} (ok : access h i k v = true) : Read h i k v :=
  static_get (of_decide_eq_true ok)

def via (h : Memory) (r : Side) (fn : ObjectId) :=
  access h fn (key "call") (.object (callId r))

theorem different_calls : callId .main ≠ callId .guest := by
  exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))

theorem inherited (r : Side) :
    via home r (r.atId IteratorFrom.nextFn) = true ∧
    via home r (r.atId IteratorTrace.nextFn) = true ∧
    via home r (r.atId IteratorTrace.returnFn) = true ∧
    access home (r.atId IteratorFrom.returnFn) (key "bind") (.object (bindId r)) = true := by
  cases r <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.IteratorForeign
