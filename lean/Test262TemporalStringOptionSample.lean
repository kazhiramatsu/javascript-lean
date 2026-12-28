import Test262TemporalStringOptionCompute

/-!
Allocate helper arguments independently of the option bag. The two
observer getters receive fresh, distinct identities in the calling
world. Projection into the conversion model identifies them by role.
Symbol() advances the world's supply exactly once.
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

abbrev V := Objects.Value

def observedBox (r : Realm) (number string : ObjectId) : Object where
  prototype := some r.objectProto
  properties := [(Conversion.valueOfKey,.accessor (some number) none true true),
    (Conversion.toStringKey,.accessor (some string) none true true)]

inductive Supplied (r : Realm) (w : World S) : Sample → V → World S → Prop where
  | null : Supplied r w .null (.primitive .null) w
  | yes : Supplied r w .yes (.primitive (.flag true)) w
  | no : Supplied r w .no (.primitive (.flag false)) w
  | symbol : Supplied r w .symbol (.symbol w.symbol) { w with symbol := w.symbol+1 }
  | number : Supplied r w .number (.primitive (.number (.ofNat 2))) w
  | big : Supplied r w .big (.primitive (.big 2)) w
  | plain {o} : o = {prototype := some r.objectProto} →
      Supplied r w .plain (.object w.heap.nodes.length) (w.push o none)
  | observer {i j k u v o} :
      i = w.heap.nodes.length → u = w.push {} none →
      j = u.heap.nodes.length → v = u.push {} none →
      k = v.heap.nodes.length → o = observedBox r i j →
      i ≠ j → i ≠ k → j ≠ k →
      Supplied r w .observer (.object k) (v.push o none)

theorem supply (r : Realm) (w : World S) (s : Sample) :
    ∃ x t, Supplied r w s x t ∧ w.extendsHeap t := by
  cases s
  case null => exact ⟨_,_,.null,World.unchanged _⟩
  case yes => exact ⟨_,_,.yes,World.unchanged _⟩
  case no => exact ⟨_,_,.no,World.unchanged _⟩
  case symbol => exact ⟨_,_,.symbol,rfl,fun _ _ node => ⟨node,rfl⟩⟩
  case number => exact ⟨_,_,.number,World.unchanged _⟩
  case big => exact ⟨_,_,.big,World.unchanged _⟩
  case plain => exact ⟨_,_,.plain rfl,World.push_preserves _ _ _⟩
  case observer =>
    let u := w.push {} none
    let v := u.push {} none
    let i := w.heap.nodes.length
    let j := u.heap.nodes.length
    let k := v.heap.nodes.length
    let o := observedBox r i j
    obtain ⟨_,first,_,wu⟩ := World.push_state w {} none
    obtain ⟨_,next,_,uv⟩ := World.push_state u {} none
    have ij : i < j := Heap.node_lt first
    have jk : j < k := Heap.node_lt next
    exact ⟨_,_,.observer (o := o) rfl rfl rfl rfl rfl rfl
      (Nat.ne_of_lt ij) (Nat.ne_of_lt (Nat.lt_trans ij jk)) (Nat.ne_of_lt jk),
      World.append wu (World.append uv (World.push_preserves _ _ _))⟩

end JsProof.Test262.TemporalStringOption
