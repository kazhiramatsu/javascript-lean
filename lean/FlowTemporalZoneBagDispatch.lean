import FlowTemporalZoneBagPeer
import FlowTemporalFutureEntry

/-!
Check instance compatibility and actual method lookup on the live
receiver. The brand check occurs after evaluation of the argument
bag. A prototype call uses the bag's allocated object as its single
argument. Static methods have no brand check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}
open TemporalTransferComposition (binding binding_iff reads)


def peer (r : Realm) (i : ObjectId) : Option Point → TemporalWorld.Code S Unit
  | none => .done ()
  | some p =>
    TemporalWorld.seq (TemporalInvalidComposition.ready r .zonedDateTime i)
      (.read fun w => ensure (decide (w.internal i = some (.zonedUTC p.n)) && p.check))

theorem peer_iff : Runs sys (peer r i b) w () t ↔ Peer r w b i ∧ w = t := by
  cases b with
  | none =>
    rw [peer,Runs.done_iff,and_iff_right rfl]
    exact ⟨fun eq => ⟨(fun _ impossible => nomatch impossible),eq⟩,fun h => h.2⟩
  | some p =>
    rw [peer,reads TemporalInvalidComposition.ready_iff,Runs.read_iff,ensure_iff,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨ready,slot,same⟩
      exact ⟨fun _ eq => by cases eq;exact ⟨ready,slot⟩,same⟩
    · rintro ⟨atPeer,same⟩
      exact ⟨(atPeer p rfl).1,(atPeer p rfl).2,same⟩

def member (r : Realm) (k : TemporalZoneBag.Kind) (i : ObjectId) : TemporalWorld.Code S Unit :=
  if k.op.proto then TemporalWorld.checkAt 2 i (key k.op.name) (.object r.fn)
  else .done ()

theorem member_iff : Runs sys (member r k i) w () t ↔ TemporalZoneBag.Method r k i w ∧ w = t := by
  unfold member TemporalZoneBag.Method
  cases k.op.proto with
  | false =>
    rw [ite_eq_right (by decide : false ≠ true),Runs.done_iff,and_iff_right rfl]
    exact ⟨fun eq => ⟨(fun impossible => nomatch impossible),eq⟩,fun h => h.2⟩
  | true =>
    rw [ite_eq_left rfl,TemporalWorld.checkAt_iff]
    exact ⟨fun h => ⟨fun _ => h.1,h.2⟩,fun h => ⟨h.1 rfl,h.2⟩⟩

def brand (k : TemporalZoneBag.Kind) (i j : ObjectId) : TemporalWorld.Code S Unit :=
  if k.op.proto then
    .read fun w => TemporalWorld.seq (ensure (w.slots i .zonedDateTime))
      (TemporalFutureComposition.gate .zonedDateTime i [.object j])
  else .done ()

theorem brand_iff : Runs sys (brand k i j) w () t ↔ Brand k i j w ∧ w = t := by
  unfold brand Brand
  cases k.op.proto with
  | false =>
    rw [ite_eq_right (by decide : false ≠ true),Runs.done_iff,and_iff_right rfl]
    exact ⟨fun eq => ⟨(fun impossible => nomatch impossible),eq⟩,fun h => h.2⟩
  | true =>
    rw [ite_eq_left rfl,Runs.read_iff,reads ensure_iff,TemporalFutureComposition.gate_iff]
    exact ⟨fun ⟨tag,dispatch,same⟩ => ⟨fun _ => ⟨tag,dispatch V⟩,same⟩,
      fun h => ⟨(h.1 rfl).1,fun _ f => Objects.Temporal.accepted (h.1 rfl).1 _ _ f,h.2⟩⟩

def resolve (strict : Bool) (global : Object) (r : Realm) (k : TemporalZoneBag.Kind)
    (b : Option Point) (i : ObjectId) : TemporalWorld.Code S Unit :=
  TemporalWorld.seq (peer r i b) <|
  TemporalWorld.seq (TemporalWorld.path strict global r.root r.fn k.site.target) <|
  TemporalWorld.seq (member r k i) (ensure (r.calls r.fn))

structure Resolved (strict : Bool) (r : Realm) (k : TemporalZoneBag.Kind)
    (b : Option Point) (i : ObjectId) (w : World S) : Prop where
  source : Peer r w b i
  listed : k.site.target.Listed
  lookup : TemporalBuiltin.Resolved strict w.heap r.root r.fn k.site.target
  called : r.calls r.fn = true
  method : TemporalZoneBag.Method r k i w

theorem resolve_iff :
    Runs sys (resolve strict global r k b i) w () t ↔ Resolved strict r k b i w ∧ w = t := by
  rw [resolve,reads peer_iff,TemporalWorld.path_step,reads member_iff,ensure_iff]
  exact ⟨fun ⟨src,path,read,call,same⟩ => ⟨⟨src,
    TemporalBuiltin.listed (by cases k <;> rfl),path,call,read⟩,same⟩,
    fun ⟨ok,same⟩ => ⟨ok.source,ok.lookup,ok.method,ok.called,same⟩⟩

end JsProof.Test262.TemporalZoneBagComposition
