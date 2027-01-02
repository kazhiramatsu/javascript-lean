import FlowErrorPrototypeFixed

/-!
A stable for-in walk still visits hidden descriptors. The count fold
uses emitted keys only and cannot see an inherited shadow for the
non-enumerable own prototype property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorPrototypeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.Conversion (toStringKey valueOfKey)
open ErrorPrototype (V Store ctor protoId base instanceHeap modified prototype)
open ErrorRender (text noGetters tags)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {S : Type} {w u : Heap S} {i : ObjectId} {v : V} {b : Bool} {n : Nat}

open ErrorPrototype (h)
open Objects.ForIn (Cursor still start)

def entries (fuel : Nat) (c : Cursor) : Code (Heap S) (List Text) :=
  Flow.ForInLoop.walk (fun _ => .done ()) fuel c

theorem entries_iff {keys : List Text} {c : Cursor} :
    Trace (entries n c) w keys u ↔ Objects.ForIn.run still n w c = some (keys,u) := by
  have frozen : Flow.ForInLoop.Models (S := S) (fun _ => .done ()) still := fun _ _ => rfl
  rw [Trace,trace_iff,entries,Flow.ForInLoop.walk_effect frozen]

theorem hidden {keys : List Text}
    (fixed : Trace (descriptor i) w (.data v false false false) w)
    (path : Trace (entries n (start i)) w keys u) : ascii "prototype" ∉ keys :=
  (descriptor_iff.mp fixed).hidden (entries_iff.mp path)

def tally : List Text → Code (Heap S) Nat
  | [] => .done 0
  | key::keys =>
    let hit := if ascii "prototype" = key then 1 else 0
    (tally keys).bind fun rest => .done (hit + rest)

theorem tally_eq (keys : List Text) (state : Heap S) :
    effect (tally keys) state = some (ErrorPrototype.count (ascii "prototype") keys,state) := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    rw [tally,ErrorPrototype.count]
    dsimp only
    rw [sequence,ih]
    rfl

def loop : Code (Heap Unit) Nat := (entries 24 (start ctor)).bind tally

theorem loop_iff : Trace loop h n h ↔ ErrorPrototype.enumClaim n := by
  rw [loop,bind_iff]
  constructor
  · rintro ⟨keys,_,path,total⟩
    rw [Trace,trace_iff,tally_eq,Option.some.injEq,Prod.mk.injEq] at total
    obtain ⟨rfl,rfl⟩ := total
    exact ⟨ErrorPrototype.fixed .error,keys,entries_iff.mp path,rfl⟩
  · rintro ⟨_,keys,found,rfl⟩
    exact ⟨_,_,entries_iff.mpr found,trace_iff.mpr (tally_eq ..)⟩

theorem zero (ok : Trace loop h n h) : n = 0 := ErrorPrototype.enum_zero (loop_iff.mp ok)

end JsProof.Test262.ErrorPrototypeComposition
