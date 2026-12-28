import Test262TemporalStringOptionSample

/-!
The entry world contains an ordinary object with precisely the option
argument produced for this invocation. Resolve present and absent
properties with the same receiver even after copying the operand.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalRound (Point Converted Held Created)
open TemporalTypes (Global TypeErrorInfo)
open TemporalOptions (Clean)
open Rounding (Mode)

variable {p : Program} {a b out : Point} {arg : Option Point} {m : Mode} {u : Text}
  {S : Type} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId} {w t v z : World S}
  {strict : Bool} {s : Sample}

variable {x : V} {bag : CoerceOption.Bag}

def config (r : Realm) (b : CoerceOption.Bag) (x : V) :=
  let base : Object := { prototype := some r.objectProto }
  let body := match b.unit with
    | none => base
    | some unit => base.put (key .smallestUnit) (.data (.primitive (.text unit)) true true true)
  body.put (key b.field) (.data x true true true)

def item (b : CoerceOption.Bag) (x : V) (k : Field) : V :=
  if k = b.field then x else
    match b.fixed k with
    | none => .undef
    | some y => .primitive (.text y)

theorem projection (s : Sample) (b : CoerceOption.Bag) (k : Field) :
    item b s.value k = readValue b s k := rfl

def Visible (w : World S) (i : ObjectId) (b : CoerceOption.Bag) (x : V) :=
  ∀ (access : Calls S) (k : Field),
    Get access w.heap i (key k) (.object i) 2 (.normal (item b x k),w.heap)

theorem visible (clean : Clean r w) (node : w.heap.node i = some (config r bag x)) :
    Visible w i bag x := by
  intro _ k
  by_cases same : k = bag.field
  · subst k
    rw [item,ite_eq_left rfl]
    exact ⟨_,Search.own node (Object.own_put _ _ _),Objects.Read.data⟩
  rw [item,ite_eq_right same]
  have ne := CoerceOption.distinct same
  cases fixed : bag.fixed k with
  | none =>
    have miss : (config r bag x).own (key k) = none := by
      rw [config,Object.own_put_other _ ne]
      by_cases small : k = .smallestUnit
      · rw [CoerceOption.Bag.fixed,ite_eq_left small] at fixed
        rw [fixed]
        rfl
      cases bag.unit with
      | none => rfl
      | some u =>
        rw [Object.own_put_other _ (CoerceOption.distinct small)]
        rfl
    have proto : (config r bag x).prototype = some r.objectProto := by
      unfold config
      cases bag.unit <;> rfl
    obtain ⟨_,base,parent,missing⟩ := clean
    have named : TemporalOptions.fieldKey k = key k := by cases k <;> rfl
    exact ⟨_,Search.parent node miss proto (.missing base (named ▸ missing k) parent),Objects.Read.absent⟩
  | some y =>
    unfold CoerceOption.Bag.fixed at fixed
    split at fixed
    · next eq =>
      subst k
      have own : (config r bag x).own (key .smallestUnit) =
          some (.data (.primitive (.text y)) true true true) := by
        rw [config,Object.own_put_other _ ne,fixed]
        exact Object.own_put _ _ _
      exact ⟨_,Search.own node own,Objects.Read.data⟩
    · cases fixed

theorem suppliedValue (see : Visible w i bag x) (access : Calls S) :
    Get access w.heap i (key bag.field) (.object i) 2 (.normal x,w.heap) := by
  have h := see access bag.field
  rw [item,ite_eq_left rfl] at h
  exact h

end JsProof.Test262.TemporalStringOption
