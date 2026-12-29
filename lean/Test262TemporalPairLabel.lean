import Test262TemporalPairDifference

/-!
The optional message is evaluated even on a passing assertion. Project
year, monthCode and day from each of the original receivers. Both
integers are exact and the accepted strings contain only ASCII.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalEnd (Field)
open TemporalConstruct (Literal)

def digits (z : Int) : Text :=
  let ns := (Nat.toDigits 10 z.natAbs).map Char.toNat
  if z < 0 then 45 :: ns else ns

def label (v : DateValue) :=
  digits v.place.year ++ ascii "-" ++ ascii (Shift.sourceCode v).text ++ ascii "-" ++ digits v.place.day

def message (v z : DateValue) (week : Bool) :=
  label v ++ ascii " : " ++ label z ++ ascii (if week then " largestUnit weeks" else " largestUnit days")

structure ReadField (w : World S) (c : Context) (i : ObjectId) (name : String)
    (fn : ObjectId) (out : V) : Prop where
  read : ∀ call : Calls S, call fn (.object i) [] w.heap = (.normal out,w.heap) →
    Get call w.heap i (key name) (.object i) 2 (.normal out,w.heap)
  enter : Objects.Temporal.enter w.slots (.require c.p.kind.family) (.object i) [] w.heap
    (fun _ _ h => some (.normal out,h)) = some (.normal out,w.heap)

structure Label (r : Host) (c : Context) (w : World S) (a : Calendars) (i : ObjectId)
    (v : DateValue) : Prop where
  current : At r.host c.p v w a i
  decoded : ∃ x, w.internal i = some x ∧
    decode c.p.system c.p.kind v.place.year x = some (v.read c.p.system c.p.kind) ∧
    (v.read c.p.system c.p.kind).day = some v.place.day
  getters : ∃ yf mf,
    Field r.parent c.p w "year" yf ∧ ReadField w c i "year" yf (num v.place.year) ∧
    Field r.parent c.p w "monthCode" mf ∧
      ReadField w c i "monthCode" mf (.primitive (.text (ascii (Shift.sourceCode v).text))) ∧
    Field r.parent c.p w "day" r.day ∧ ReadField w c i "day" r.day (num v.place.day)
  year : (Literal.integer v.place.year).Exact
  day : (Literal.integer v.place.day).Exact

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}

theorem get {name : String} {fn : ObjectId} (slot : At r.host c.p v w a i)
    (field : Field r.parent c.p w name fn) (out : V) : ReadField w c i name fn out := by
  obtain ⟨o,node,own⟩ := field.1
  refine ⟨?_,accepted slot.brand _ _ _⟩
  intro call eq
  refine ⟨_,Search.parent slot.node rfl rfl (.own node own),?_⟩
  rw [← eq]
  exact Objects.Read.getter

theorem labelled (full : Full r c.p w) (kind : c.p.kind ≠ .yearMonth)
    (slot : At r.host c.p v w a i) (ok : Shift.Valid c.p.system c.p.kind v)
    (safe : labelSafe v) : Label r c w a i v := by
  obtain ⟨_,yf,mf,_,_,y,m⟩ := full.extra kind
  have day := full.ready.live.before.fields.day
  obtain ⟨ys,ds⟩ := Bool.and_eq_true_iff.mp safe
  refine ⟨slot,⟨_,slot.slot,ok.read.1,?_⟩,
    ⟨yf,mf,y,get (r := r) (c := c) slot y _,m,get (r := r) (c := c) slot m _,
      day,get (r := r) (c := c) slot day _⟩,Literal.exact_value ys,Literal.exact_value ds⟩
  exact ite_eq_right kind

theorem labels (full : Full r c.p w) (kind : c.p.kind ≠ .yearMonth) (src : Source r c s w a)
    (ok : safe c s.first s.second) :
    Label r c w a s.left s.first ∧ Label r c w a s.right s.second := by
  rw [safe,ite_eq_right kind,Bool.and_eq_true] at ok
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok.2
  exact ⟨labelled full kind src.left src.first x,labelled full kind src.right src.second y⟩

end JsProof.Test262.TemporalPair
