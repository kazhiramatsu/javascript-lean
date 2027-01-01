import FlowTemporalBoundaryInvoke

/-!
A numeric getter is observable through any hooks satisfying its local
call contract. Check lookup and receiver brand separately. The actual
day and month width come from decoding the receiver's own payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalEnd (GetNumber dayFrom widthFrom)
open TemporalBoundary (ReadDay AssertMinimum)
open CountedLoop (value)
variable {x : String} {fn n : Nat}

def getter (p : Params) (i : ObjectId) (name : String) (fn n : Nat) : Plan S :=
  before (fun w _ => ∀ call : Calls S, call fn (.object i) [] w.heap = (.normal (value n),w.heap) →
      Objects.get call w.heap i (key name) (.object i) 2 = some (.normal (value n),w.heap)) <|
    check fun w _ =>
      enter w.slots (.require p.kind.family) (.object i) [] w.heap
        (fun _ _ h => some (.normal (value n),h)) = some (.normal (value n),w.heap)

theorem getter_iff : Pass (getter p i x fn n) w a t b ↔
    GetNumber w i p x fn n ∧ t = w ∧ b = a := by
  rw [getter,before_iff,check_iff]
  exact ⟨fun ⟨control,brand,eq⟩ => ⟨⟨fun call v => get_iff.mpr (control call v),brand⟩,eq⟩,
    fun ⟨h,eq⟩ => ⟨fun call v => get_iff.mp (h.read call v),h.brand,eq⟩⟩

def day (r : Host) (p : Params) (i : ObjectId) (v : DateValue) : Plan S :=
  after (getter p i "day" r.day v.place.day) fun w _ =>
    ∃ payload, w.internal i = some payload ∧ dayFrom p v.place.year payload = some v.place.day

theorem day_iff :
    Pass (day r p i v) w a t b ↔ ReadDay r p i v w ∧ t = w ∧ b = a := by
  rw [day,after_iff,getter_iff]
  constructor
  · rintro ⟨⟨get,rfl,rfl⟩,slot⟩; exact ⟨⟨get,slot⟩,rfl,rfl⟩
  · rintro ⟨seen,rfl,rfl⟩; exact ⟨⟨seen.get,rfl,rfl⟩,seen.actual⟩

def minimum (r : Host) (p : Params) (i j : ObjectId) (v z : DateValue) : Plan S :=
  seq (day r p j z) <|
    seq (day r p i v) <|
      choose fun n =>
        after (getter p j "daysInMonth" r.count n) fun t _ =>
          ∃ payload, t.internal j = some payload ∧ widthFrom p.system z.place.year payload = some n ∧
            TemporalYear.Same (value z.place.day) (value (min v.place.day n))

theorem minimum_iff : Pass (minimum r p i j v z) w a t b ↔ AssertMinimum r p i j v z w ∧
    t = w ∧ b = a := by
  rw [minimum,seq_iff]
  constructor
  · rintro ⟨m,l,first,rest⟩
    obtain ⟨left,rfl,rfl⟩ := day_iff.mp first
    obtain ⟨u,h,second,tail⟩ := seq_iff.mp rest
    obtain ⟨right,rfl,rfl⟩ := day_iff.mp second
    obtain ⟨n,last⟩ := choose_iff.mp tail
    obtain ⟨read,x,payload⟩ := after_iff.mp last
    obtain ⟨get,rfl,rfl⟩ := getter_iff.mp read
    exact ⟨⟨left,right,n,x,get,payload⟩,rfl,rfl⟩
  · rintro ⟨⟨left,right,n,x,get,payload⟩,rfl,rfl⟩
    exact ⟨_,_,day_iff.mpr ⟨left,rfl,rfl⟩,seq_iff.mpr ⟨_,_,day_iff.mpr ⟨right,rfl,rfl⟩,
      choose_iff.mpr ⟨n,after_iff.mpr ⟨getter_iff.mpr ⟨get,rfl,rfl⟩,x,payload⟩⟩⟩⟩

end JsProof.Test262.TemporalBoundaryComposition
