import FlowTemporalPairRequest

/-!
Calculate a duration from the two current internal payloads.
The second identity refers to the newly allocated copy. The date
calendars must match at that point. The output check reads back the
actual prototype, payload and brand of the returned duration.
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

open TemporalPair (delta DurationAt Accepted FreshCopy)

def readPayloads (c : Context) (v z : DateValue) (week : Bool) (i n : ObjectId) : Plan S :=
  before (fun _ b => b i = b n) <|
  check fun u _ => (do
    let x ← u.internal i
    let y ← u.internal n
    Difference.fromPayload c.p.kind week c.sub x y) = some (delta c week v z)

theorem payloads_iff :
    Pass (readPayloads c v z week i n) w a t b ↔
      (∃ x y, w.internal i = some x ∧ w.internal n = some y ∧ a i = a n ∧
        Difference.fromPayload c.p.kind week c.sub x y = some (delta c week v z)) ∧ t = w ∧ b = a := by
  rw [readPayloads,before_iff,check_iff]
  constructor
  · rintro ⟨same,hit,eq⟩
    obtain ⟨x,one,rest⟩ := Shift.unpack hit
    obtain ⟨y,two,done⟩ := Shift.unpack rest
    exact ⟨⟨x,y,one,two,same,done⟩,eq⟩
  · rintro ⟨⟨x,y,one,two,same,done⟩,eq⟩
    exact ⟨same,Assign.bind_some_iff.mpr ⟨x,one,Assign.bind_some_iff.mpr ⟨y,two,done⟩⟩,eq⟩

def finish (r : Host) (d : Duration) (id : ObjectId) : Plan S :=
  expect (TemporalFields.create (fun _ => r.durationProto) (.duration d)) id

theorem finish_iff {dur : Duration} :
    Pass (finish r dur id) w a t b ↔
      w.create (fun _ => r.durationProto) (.duration dur) = some (id,t) ∧
      World.Created w (fun _ => r.durationProto) (.duration dur) id t ∧ b = a := by
  rw [finish,expect_iff,TemporalFields.create_iff,and_assoc]

def seen (r : Host) (d : Duration) (id : ObjectId) (w : World S) :=
  w.heap.node id = some {prototype := some r.durationProto} ∧ w.internal id = some (.duration d) ∧
    w.slots id .duration = true

theorem seen_iff {dur : Duration} : seen r dur id w ↔ DurationAt r dur w id :=
  ⟨fun ⟨n,s,b⟩ => ⟨n,s,b⟩,fun h => ⟨h.node,h.slot,h.brand⟩⟩

def calculate (r : Host) (c : Context) (v z : DateValue) (tag : Option Civil.System)
    (i : ObjectId) (original : World S) (week : Bool) (id : ObjectId) : Plan S :=
  capture fun m _ =>
    let n := m.heap.nodes.length
    seq (copy r c z tag n) <|
    seq (options c.p.kind week original.heap.nodes.length) <|
    seq (readPayloads c v z week i n) (finish r (delta c week v z) id)

theorem calculate_iff :
    Pass (calculate r c v z tag i w week id) m a t b ↔
      ∃ n u x y, FreshCopy r c z tag m a n u b ∧ Accepted c.p.kind w u week ∧
        u.internal i = some x ∧ u.internal n = some y ∧ b i = b n ∧
        Difference.fromPayload c.p.kind week c.sub x y = some (delta c week v z) ∧
        u.create (fun _ => r.durationProto) (.duration (delta c week v z)) = some (id,t) ∧
        World.Created u (fun _ => r.durationProto) (.duration (delta c week v z)) id t := by
  rw [calculate,capture_iff]
  dsimp only
  rw [seq_iff]
  constructor
  · rintro ⟨u,l,step,rest⟩
    obtain ⟨h,d,reads,more⟩ := seq_iff.mp rest
    obtain ⟨valid,rfl,rfl⟩ := (options_iff (w:=w)).mp reads
    obtain ⟨k,g,data,endstep⟩ := seq_iff.mp more
    obtain ⟨⟨x,y,left,right,same,diff⟩,rfl,rfl⟩ := payloads_iff.mp data
    obtain ⟨create,new,rfl⟩ := finish_iff.mp endstep
    exact ⟨_,_,x,y,copy_iff.mp step,valid,left,right,same,diff,create,new⟩
  · rintro ⟨n,u,x,y,step,valid,left,right,same,diff,create,new⟩
    have fresh := creation_id step.create
    subst n
    exact ⟨u,b,copy_iff.mpr step,seq_iff.mpr ⟨u,b,(options_iff (w:=w)).mpr ⟨valid,rfl,rfl⟩,
      seq_iff.mpr ⟨u,b,payloads_iff.mpr ⟨⟨x,y,left,right,same,diff⟩,rfl,rfl⟩,
        finish_iff.mpr ⟨create,new,rfl⟩⟩⟩⟩

end JsProof.Test262.TemporalPairComposition
