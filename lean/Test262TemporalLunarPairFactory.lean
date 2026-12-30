import Test262TemporalLunarPairArray
import Test262TemporalLunarReverseCalls

/-!
The two property bags use different fields. Both constructions create
fresh objects. Their internal payloads and calendar identifiers still
agree after the optional conversion to a plain date-time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMerge (Calendars put)
open TemporalLunarDelta (Built build)
open TemporalLunarUpdate (Held assigned Projection project)
open TemporalLunarReverse (Argument literal)

variable {S : Type} {w t : World S} {r : Host} {p : Params}
  {x : Row} {o : Overflow} {a b : DateValue} {i j : ObjectId}

def From (strict : Bool) (r : Host) (p : Params) (fs : Civil.Fields) (a : DateValue)
    (w : World S) (i : ObjectId) (t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory ∧
    ∃ u, Argument r w (arguments p fs) u ∧
      Initial p fs a ∧ Built r u p.kind a i t ∧ w.extendsHeap u

theorem constructFrom (strict : Bool) (live : Live r p w) {fs : Civil.Fields}
    (ordinary : TagOrder.ordinary (arguments p fs)) (init : Initial p fs a)
    (valid : (payload p.kind a).valid) :
    ∃ i t, From strict r p fs a w i t ∧ w.extendsHeap t := by
  obtain ⟨u,arg,keep⟩ := literal r w ordinary
  obtain ⟨i,t,h,more⟩ := build r u valid
  exact ⟨i,t,⟨live.before.fields.live.lookup strict,u,arg,init,h,keep⟩,World.append keep more⟩

def Matching (r : Host) (p : Params) (a : DateValue) (t : World S) (i j : ObjectId) :=
  i ≠ j ∧ ∃ calendars, Held r p a t calendars i ∧ Held r p a t calendars j ∧
    t.internal i = t.internal j ∧ calendars i = calendars j

def Pair (strict : Bool) (r : Host) (p : Params) (x : Row) (a : DateValue) (w t : World S) :=
  ∃ i j u v z, Calculated p x a ∧
    From strict r p (x.input p.kind false) a w i u ∧
    Projection r p a u v ∧ From strict r p (x.input p.kind true) a v j z ∧
    Projection r p a z t ∧ Matching r p a t i j

theorem issue (strict : Bool) (live : Live r p w) (ok : Cases p o x a b) :
    ∃ t, Pair strict r p x a w t ∧ w.extendsHeap t := by
  obtain ⟨i,u,first,e⟩ := constructFrom strict live ok.number (ok.values.calls false) ok.values.valid
  obtain ⟨v,one,f⟩ := project r u ok.values.checked
  have left := World.append e f
  obtain ⟨j,z,second,g⟩ := constructFrom strict (live.keep left) ok.code
    (ok.values.calls true) ok.values.valid
  obtain ⟨t,two,h⟩ := project r z ok.values.checked
  refine ⟨t,⟨i,j,u,v,z,ok.values,first,one,second,two,?_⟩,World.append left (World.append g h)⟩
  obtain ⟨_,_,_,initial,_⟩ := first.2
  obtain ⟨_,_,_,final,kept⟩ := second.2
  let store := put (fun _ => none) i p.system
  have earlier := ((assigned p (fun _ => none) initial).keep f).keep kept
  have ne := earlier.fresh final.1.2.1
  have firstAt := ((earlier.keep final.1.2.2.2.2.2.2).keep h).other ne
  have secondAt := (assigned p store final).keep h
  exact ⟨ne,_,firstAt,secondAt,firstAt.slot.trans secondAt.slot.symm,
    firstAt.calendar.trans secondAt.calendar.symm⟩

end JsProof.Test262.TemporalLunarPair
