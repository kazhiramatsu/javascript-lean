import FlowTemporalZoneBagReplay

/-!
Only the old concrete fixture needs an unbranded constructor. An old
prototype method cannot use that constructor as its instance. This
derives, even for dynamically chosen peers, when a bound source is
mandatory. New input worlds require only the original State.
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
open TemporalInfinity (Series Sequence)
open TemporalZoneComposition (Loop)
variable {v : Option Point}
variable {w₀ u₀ t₀ : World T} {r₀ : Realm} {i₀ j₀ : ObjectId} {mode : Bool}


def Bare (r : Realm) (w : World S) :=
  (∃ o, w.heap.node r.ctor = some o) ∧ w.internal r.ctor = none

theorem bare (k : TemporalZoneBag.Kind) : Bare realm (world k) := ⟨⟨_,rfl⟩,rfl⟩

theorem bare_later (first : Bare r w) (ext : w.extendsHeap t) : Bare r t := by
  obtain ⟨⟨o,node⟩,slot⟩ := first
  exact ⟨⟨o,(ext.2 _ _ node).1⟩,(ext.2 _ _ node).2.trans slot⟩

def Anchor (r : Realm) (b : Option Point) (i : ObjectId) := b = none → i = r.ctor

theorem needs_peer (old : Call mode r₀ k b i₀ x a w₀ t₀) (clean : Bare r₀ w₀)
    (start : Anchor r₀ b i₀) (proto : k.op.proto = true) : ∃ p, b = some p := by
  cases b with
  | some p => exact ⟨p,rfl⟩
  | none =>
    obtain ⟨j,u,_,_,made,tag,_⟩ := old.arguments
    have slot := (bare_later clean (TemporalFields.retained made).1).2
    have body := (tag proto).1
    rw [start rfl,World.slots,slot] at body
    cases body

theorem replay_call (live : State r k w) (src : Peer r w b i)
    (clean : Bare r₀ w₀) (start : Anchor r₀ b i₀)
    (old : Call mode r₀ k b i₀ x a w₀ t₀) :
    ∃ t, Called strict r k b i x a w t ∧ w.extendsHeap t := by
  have ready : k.op.proto = true → TemporalInvalid.Ready r w .zonedDateTime i := by
    intro proto
    obtain ⟨p,eq⟩ := needs_peer old clean start proto
    exact (src p eq).1
  have entry : Resolved strict r k b i w :=
    ⟨src,old.listed,live.active.resolved strict,live.active.callable,
      fun proto => TemporalInvalid.Ready.method (ready proto) live.active proto⟩
  obtain ⟨_,_,_,choice,_,_,oldCopy,oldRead,_,oldFinish⟩ := old.arguments
  obtain ⟨j,u,made,plain,wu⟩ := TemporalTypes.made r w (a.civil.bag x)
  have tag : Brand k i j u := by
    intro proto
    have slot := ((ready proto).preserved wu).branded
    exact ⟨slot,fun f => Objects.Temporal.accepted slot _ _ f⟩
  obtain ⟨v,copy,uv⟩ := recopy (live.later wu) (src.later wu) oldCopy
  have ext := World.append wu uv
  have access := reconvert (plain.preserved uv) (live.later ext).clean oldRead
  obtain ⟨t,result⟩ := replay_finish (strict:=strict) (live.later ext) (src.later ext) oldFinish
  have out : Called strict r k b i x a w t := ⟨entry,j,u,v,choice,made,tag,copy,access,result⟩
  exact ⟨t,out,called_frame out⟩

end JsProof.Test262.TemporalZoneBagComposition
