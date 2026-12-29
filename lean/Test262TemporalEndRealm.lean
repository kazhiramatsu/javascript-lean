import Test262TemporalEndSyntax

/-!
The two getter functions and with live on one prototype. The same
branded slots used for method entry are required for getter entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalEnd
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key str)
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
open TopLevel (Env Cell Goal)
open TemporalDay (Trial Extension Step)
open CountedLoop (value)

open IntrinsicOwn (HasSlot)
structure Realm extends host : TemporalMerge.Realm where
  count : ObjectId
  day : ObjectId

def Field (r : Realm) (p : Params) (w : World S) (name : String) (fn : ObjectId) :=
  HasSlot w.heap (r.prototype p.kind.family) (key name) (TemporalGetter.field fn) ∧
  r.calls fn = true

structure Valid (r : Realm) (p : Params) (w : World S) : Prop where
  live : Live r.host p w
  count : Field r p w "daysInMonth" r.count
  day : Field r p w "day" r.day

variable {S : Type} {w t : World S} {store : Calendars} {p : Params} {r : Realm}
  {i fn : ObjectId} {name : String} {v : DateValue}

theorem Valid.keep (valid : Valid r p w) (ex : w.extendsHeap t) : Valid r p t :=
  ⟨valid.live.keep ex,⟨TemporalBrand.keeps ex valid.count.1,valid.count.2⟩,
    ⟨TemporalBrand.keeps ex valid.day.1,valid.day.2⟩⟩

structure GetNumber (w : World S) (i : ObjectId) (p : Params) (name : String) (fn n : Nat) : Prop where
  read : ∀ call : Calls S, call fn (.object i) [] w.heap = (.normal (value n),w.heap) →
    Get call w.heap i (key name) (.object i) 2 (.normal (value n),w.heap)
  brand : enter w.slots (.require p.kind.family) (.object i) [] w.heap
    (fun _ _ h => some (.normal (value n),h)) = some (.normal (value n),w.heap)

theorem getter (slot : At r.host p v w store i) (field : Field r p w name fn) (n : Nat) :
    GetNumber w i p name fn n := by
  obtain ⟨o,node,own⟩ := field.1
  refine ⟨?_,accepted slot.brand _ _ _⟩
  intro call eq
  refine ⟨_,Search.parent slot.node rfl rfl (.own node own),?_⟩
  rw [← eq]
  exact Objects.Read.getter

namespace Example
open TemporalInvalid.Example (box)
open TemporalMerge.Example (ctor)

def realm : Realm :=
  ⟨⟨⟨⟨0,1,2,3,fun _ => 4,5,fun i => i == 3 || i == 5 || i == 7 || i == 9 ||
    i == 10 || i == 11 || i == 12⟩,6,7⟩,⟨8,9⟩,10⟩,11,12⟩

def prototype :=
  ((box "with" 5).put (key "day") (TemporalGetter.field 12)).put
    (key "daysInMonth") (TemporalGetter.field 11)

def world (p : Params) : World Unit :=
  ⟨⟨[box p.kind.family.name 3,{}, {},ctor,prototype,{},box "constructor" 7,{},
      box "constructor" 9,{},{},{},{}],()⟩,fun _ => none,0⟩

theorem valid (p : Params) : Valid realm p (world p) := by
  refine ⟨⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨⟨?_,?_,?_,rfl,?_⟩,?_,by decide⟩,?_,rfl⟩,
    ⟨⟨prototype,rfl,Object.own_put _ _ _⟩,rfl⟩,⟨⟨prototype,rfl,rfl⟩,rfl⟩⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,rfl⟩
  · exact ⟨prototype,rfl,rfl⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,Object.own_put _ _ _⟩

end Example
end JsProof.Test262.TemporalEnd
