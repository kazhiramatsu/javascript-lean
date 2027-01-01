import FlowTemporalShiftSeriesReturn

/-!
The target and helper must agree with the current receiver family.
The operand expression evaluates after lookup and before brand and conversion
checks. The moved payload is calculated from the supplied operands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

open TemporalInvalidComposition (member member_step gate gate_step)

def receiver (strict : Bool) (m : Host) (f : Family) (e : Env) (loc : Locations)
    (q : Query) : Code S (Payload × ObjectId) :=
  (resolveBase strict m e loc q.call.receiver).bind fun pair =>
    seq (ensure (decide (q.call.receiver.eval f e = some pair.1))) <|
      seq (ensure (decide (pair.1.family = f))) <|
        seq (member (m.atOp q.call.sub) (site f q.call.sub) pair.2) <|
          seq (ensure (m.base.calls (m.atOp q.call.sub).fn)) (.done pair)

structure Receiver (strict : Bool) (m : Host) (f : Family) (e : Env) (loc : Locations)
    (q : Query) (x : Payload) (i : ObjectId) (w t : World S) : Prop where
  value : ValueOf strict m w e loc q.call.receiver x i t
  base : q.call.receiver.eval f e = some x
  family : x.family = f
  lookup : TemporalInvalid.MemberLookup (m.atOp q.call.sub) (site f q.call.sub) t i
  callable : m.base.calls (m.atOp q.call.sub).fn = true

theorem receiver_iff : Flow.Runs sys (receiver strict m f e loc q) w (x,i) t ↔
    Receiver strict m f e loc q x i w t := by
  rw [receiver,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,read,rest⟩
    rw [test_step,decide_eq_true_eq,test_step,decide_eq_true_eq,member_step,test_step] at rest
    obtain ⟨base,family,lookup,callable,done⟩ := rest
    cases done
    exact ⟨base_iff.mp read,base,family,lookup,callable⟩
  · intro h
    refine ⟨(x,i),t,base_iff.mpr h.value,?_⟩
    rw [test_step,decide_eq_true_eq,test_step,decide_eq_true_eq,member_step,test_step]
    exact ⟨h.base,h.family,h.lookup,h.callable,.done⟩

def entry (f : Family) (q : Query) (i : ObjectId) (val : V) (x : Payload) : Code S Unit :=
  seq (gate (site f q.call.sub) i [val]) (TemporalDeltaComposition.stored i x)

theorem entry_step {tail : Code S Payload} :
    Flow.Runs sys (seq (entry f q i val x) tail) w y t ↔
    TemporalInvalid.Enters (site f q.call.sub) w i [val] ∧
    w.internal i = some x ∧ Flow.Runs sys tail w y t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,start,rest⟩
    obtain ⟨entered,read⟩ := gate_step.mp start
    obtain ⟨slot,rfl⟩ := TemporalDeltaComposition.stored_iff.mp read
    exact ⟨entered,slot,rest⟩
  · exact fun ⟨entered,slot,rest⟩ =>
      ⟨_,gate_step.mpr ⟨entered,TemporalDeltaComposition.stored_iff.mpr ⟨slot,rfl⟩⟩,rest⟩

def adjust (strict : Bool) (m : Host) (f : Family) (e : Env) (loc : Locations)
    (q : Query) (x : Payload) (i : ObjectId) : Code S Payload :=
  (argumentPlan strict m e loc q.call.arg).bind fun pair =>
    seq (ensure (decide (q.call.arg.eval f e = some pair.2))) <|
      seq (entry f q i pair.1 x) <|
          seq (ensure (negatable q.call.sub pair.2)) <|
            seq (conversion m.base q.call.sub pair.2) <| pick (step q.call.sub pair.2 x)

structure Move (strict : Bool) (m : Host) (f : Family) (e : Env) (loc : Locations)
    (q : Query) (x : Payload) (i : ObjectId) (d : Duration) (y : Payload)
    (val : V) (t h u : World S) : Prop where
  argument : ArgumentStep strict m t e loc q.call.arg val d h
  operand : q.call.arg.eval f e = some d
  enter : TemporalInvalid.Enters (site f q.call.sub) h i [val]
  brand : h.internal i = some x
  valid : negatable q.call.sub d = true
  conversion : Converted m.base q.call.sub h d u
  shift : Advanced q.call.sub d x y

theorem adjust_iff : Flow.Runs sys (adjust strict m f e loc q x i) t y u ↔
    ∃ d val h, Move strict m f e loc q x i d y val t h u := by
  rw [adjust,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨val,d⟩,h,read,rest⟩
    rw [test_step,decide_eq_true_eq,entry_step,test_step,seq_iff] at rest
    obtain ⟨operand,enter,brand,valid,_,convert,computed⟩ := rest
    obtain ⟨shift,rfl⟩ := pick_iff.mp computed
    exact ⟨d,val,h,argument_iff.mp read,operand,enter,brand,valid,
      converted_iff.mp convert,TemporalDurationMath.advanced_iff.mp shift⟩
  · rintro ⟨d,val,h,ok⟩
    refine ⟨(val,d),h,argument_iff.mpr ok.argument,?_⟩
    rw [test_step,decide_eq_true_eq,entry_step,test_step,seq_iff]
    exact ⟨ok.operand,ok.enter,ok.brand,ok.valid,_,converted_iff.mpr ok.conversion,
      pick_iff.mpr ⟨TemporalDurationMath.advanced_iff.mpr ok.shift,rfl⟩⟩

end JsProof.Test262.TemporalShiftSeriesComposition
