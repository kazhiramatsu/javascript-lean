import Test262TemporalShiftSeriesCheck

/-!
Look up the prototype method before evaluating its argument. Carry
the receiver's internal slots through the intervening allocations, then
read the fresh result using the helper selected by the actual source.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make allocate fresh lookup Env)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
variable {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
variable {b : Base} {arg : Operand} {q : Query} {p : Program} {xs : Bag} {text : Text}
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {m : Host}
open TemporalDurationString (reserve)
variable {loc : Locations} {name : String} {val : V}

structure Invocation (strict : Bool) (m : Host) (f : Family) (e : Env) (loc : Locations)
    (q : Query) (x : Payload) (d : Duration) (y : Payload)
    (i j : ObjectId) (val : V) (w t h u z : World S) : Prop where
  result : Answer f e q x d y
  receiver : ValueOf strict m w e loc q.call.receiver x i t
  lookup : TemporalInvalid.MemberLookup (m.atOp q.call.sub) (site f q.call.sub) t i
  callable : m.base.calls (m.atOp q.call.sub).fn = true
  argument : ArgumentStep strict m t e loc q.call.arg val d h
  enter : TemporalInvalid.Enters (site f q.call.sub) h i [val]
  brand : h.internal i = some x
  conversion : Converted m.base q.call.sub h d u
  policy : DefaultPolicy f
  create : Make m.base u y j z
  fresh : i ≠ j
  source : Stored m.base z i x
  output : Stored m.base z j y
  binding : ResultBound strict q.result j
  observed : TemporalDurationString.Observed m.base (site f q.call.sub) z
    (.object y) (.object j) (.fields q.fn q.expected)
  extension : w.extendsHeap z

def Invoked (strict : Bool) (m : Host) (f : Family) (e : Env) (loc : Locations)
    (q : Query) (w z : World S) :=
  ∃ x d y i j val t h u, Invocation strict m f e loc q x d y i j val w t h u z

theorem invoke (strict : Bool) (ctx : Context m f w) (locals : Locals m w e loc)
    (ok : q.pass f e = true) : ∃ z, Invoked strict m f e loc q w z ∧ w.extendsHeap z := by
  obtain ⟨x,d,y,data⟩ := accepted ok
  obtain ⟨i,t,receiver,held,wt⟩ := evaluate strict ctx locals data.base
  have lit := (ctx.keep wt).live q.call.sub
  have ready : TemporalInvalid.Ready (m.atOp q.call.sub) t f i := by
    rw [← data.family]
    exact held.ready
  have proto : (site f q.call.sub).op.proto = true := by cases q.call.sub <;> rfl
  obtain ⟨val,h,arg,th⟩ := argument strict (ctx.keep wt) (locals.keep wt) data.operand
  obtain ⟨u,converted,hu⟩ := convert m.base h data.valid
  obtain ⟨j,z,made,out,uz⟩ := allocate m.base u data.shift.valid
  have input := held.keep (World.append th hu)
  have ext := World.append (World.append wt th) (World.append hu uz)
  refine ⟨_,⟨_,_,_,_,_,_,_,_,_,data,receiver,ready.method lit proto,lit.callable,
    arg,TemporalInvalid.enters (ready.preserved th) _,(held.keep th).slot,converted,
    defaults _,made,distinct input made,input.keep uz,out,?_,.fields out data.fields,ext⟩,ext⟩
  exact fun _ _ => bound _ _ _

end JsProof.Test262.TemporalShiftSeries
