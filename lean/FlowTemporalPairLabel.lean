import FlowTemporalPairReturn

/-!
Construct the dynamic helper label by reading year, monthCode and
day in source order. Every getter is checked on the original date as
receiver and on the heap after all relevant result allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalEnd (Field)
open TemporalBoundary (num)
open TemporalPair (ReadField Label)
open TemporalConstruct (Literal)
variable {rest : Plan S} {prop : String} {fn : ObjectId} {value : V}

def getter (r : Host) (c : Context) (i : ObjectId) (name : String)
    (fn : ObjectId) (value : V) (rest : Plan S) : Plan S :=
  before (fun w _ => Field r.parent c.p w name fn) <|
  before (fun w _ => ∀ call : Calls S, call fn (.object i) [] w.heap = (.normal value,w.heap) →
      Get call w.heap i (key name) (.object i) 2 (.normal value,w.heap)) <|
  before (fun w _ => enter w.slots (.require c.p.kind.family) (.object i) [] w.heap
    (fun _ _ h => some (.normal value,h)) = some (.normal value,w.heap)) rest

theorem getter_iff :
    Pass (getter r c i prop fn value rest) w a t b ↔
    Field r.parent c.p w prop fn ∧ ReadField w c i prop fn value ∧ Pass rest w a t b := by
  rw [getter,before_iff,before_iff,before_iff]
  exact ⟨fun ⟨field,read,entry,tail⟩ => ⟨field,⟨read,entry⟩,tail⟩,
    fun ⟨field,seen,tail⟩ => ⟨field,seen.read,seen.enter,tail⟩⟩

def label (r : Host) (c : Context) (i : ObjectId) (v : DateValue) (rest : Plan S) : Plan S :=
  before (fun w a => At r.host c.p v w a i) <|
  before (fun w _ => ∃ x, w.internal i = some x ∧
      decode c.p.system c.p.kind v.place.year x = some (v.read c.p.system c.p.kind) ∧
      (v.read c.p.system c.p.kind).day = some v.place.day) <|
  choose fun yf =>
  getter r c i "year" yf (num v.place.year) <|
  before (fun _ _ => (Literal.integer v.place.year).Exact) <|
  choose fun mf =>
  getter r c i "monthCode" mf (.primitive (.text (ascii (Shift.sourceCode v).text))) <|
  getter r c i "day" r.day (num v.place.day) <|
  before (fun _ _ => (Literal.integer v.place.day).Exact) rest

theorem label_iff :
    Pass (label r c i v rest) w a t b ↔ Label r c w a i v ∧ Pass rest w a t b := by
  rw [label,before_iff,before_iff,choose_iff]
  constructor
  · rintro ⟨slot,decoded,yf,steps⟩
    rw [getter_iff,before_iff,choose_iff] at steps
    obtain ⟨year,readY,exactY,mf,tail⟩ := steps
    rw [getter_iff,getter_iff,before_iff] at tail
    obtain ⟨month,readM,day,readD,exactD,last⟩ := tail
    exact ⟨⟨slot,decoded,⟨yf,mf,year,readY,month,readM,day,readD⟩,exactY,exactD⟩,last⟩
  · rintro ⟨⟨slot,decoded,⟨yf,mf,year,readY,month,readM,day,readD⟩,exactY,exactD⟩,last⟩
    exact ⟨slot,decoded,yf,getter_iff.mpr ⟨year,readY,before_iff.mpr ⟨exactY,choose_iff.mpr
      ⟨mf,getter_iff.mpr ⟨month,readM,getter_iff.mpr ⟨day,readD,before_iff.mpr ⟨exactD,last⟩⟩⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalPairComposition
