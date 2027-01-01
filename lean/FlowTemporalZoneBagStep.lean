import FlowTemporalZoneBagCall
import FlowTemporalZoneLoop

/-!
Compute the peer once per loop iteration. A dynamic comparison
constructs and binds its own peer, whereas a static row reuses the
outside identity. Every assertion in this row sees the same peer.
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


def start (strict : Bool) (global : Object) (r : Realm) (k : TemporalZoneBag.Kind)
    (b : Option Point) (i : ObjectId) (g : Block) (x : Text) : Code S (Option Point × ObjectId) :=
  match runPeer k b g.dynamic x with
  | none => .blocked "invalid dynamic comparison peer"
  | some v =>
    if g.dynamic then (prepare strict global r v).bind fun j => .done (v,j)
    else .done (b,i)

theorem start_sound (ran : Trace (start strict global r k b i g x) w zs (v,j) u zu) :
    runPeer k b g.dynamic x = some v ∧ Enter strict r b i g v j w u ∧ Preserved w zs u zu := by
  unfold start at ran
  cases hit : runPeer k b g.dynamic x with
  | none => rw [hit,TemporalZoneComposition.Trace,Flow.Counter.trace_iff] at ran; cases ran
  | some peer =>
    rw [hit] at ran
    unfold Enter
    cases dyn : g.dynamic with
    | false =>
      rw [dyn] at ran
      obtain ⟨eq,rfl,rfl⟩ := return_iff.mp ran
      cases eq
      rw [dyn] at hit
      exact ⟨hit.symm,⟨rfl,rfl,rfl⟩,unchanged _ _⟩
    | true =>
      rw [dyn] at ran
      obtain ⟨_,_,_,prep,done⟩ := bind_iff.mp ran
      obtain ⟨eq,rfl,rfl⟩ := return_iff.mp done
      cases eq
      exact ⟨rfl,prepare_sound prep⟩

theorem start_complete (hit : runPeer k b g.dynamic x = some v)
    (entry : Enter strict r b i g v j w u) :
    ∃ zu, Trace (start strict global r k b i g x) w zs (v,j) u zu := by
  rw [start,hit]
  unfold Enter at entry
  split at entry
  · rename_i dyn
    obtain ⟨zu,start⟩ := prepare_complete (global:=global) (zs:=zs) entry
    refine ⟨zu,?_⟩
    dsimp only
    rw [ite_eq_left dyn]
    exact bind_iff.mpr ⟨_,_,zu,start,return_iff.mpr ⟨rfl,rfl,rfl⟩⟩
  · rename_i stat
    obtain ⟨rfl,rfl,rfl⟩ := entry
    refine ⟨zs,?_⟩
    dsimp only
    rw [ite_eq_right stat]
    exact return_iff.mpr ⟨rfl,rfl,rfl⟩

def Iteration (strict : Bool) (r : Realm) (k : TemporalZoneBag.Kind) (b : Option Point)
    (i : ObjectId) (g : Block) (x : Text) (w t : World S) : Prop :=
  ∃ v j u, runPeer k b g.dynamic x = some v ∧ Enter strict r b i g v j w u ∧
    Sequence (Called strict r k v j x) g.items u t

def row (strict : Bool) (global : Object) (r : Realm) (k : TemporalZoneBag.Kind)
    (b : Option Point) (i : ObjectId) (g : Block) (x : Text) : Plan S :=
  (start strict global r k b i g x).bind fun pair =>
    TemporalZoneComposition.plain (invoke strict global r k pair.1 pair.2 x) g.items

theorem row_iff : Models (S:=S) (row strict global r k b i g x) (Iteration strict r k b i g x) where
  sound := by
    intro w zs t zt run
    obtain ⟨⟨v,j⟩,u,zu,entry,calls⟩ := bind_iff.mp run
    obtain ⟨hit,prep,wu⟩ := start_sound entry
    obtain ⟨steps,ut⟩ := (TemporalZoneComposition.plain_iff (fun _ => invoke_iff)).sound calls
    exact ⟨⟨v,j,u,hit,prep,steps⟩,chain wu ut⟩
  complete := by
    rintro w zs t ⟨v,j,u,hit,entry,steps⟩
    obtain ⟨zu,prep⟩ := start_complete (global:=global) (zs:=zs) hit entry
    obtain ⟨zt,calls⟩ := (TemporalZoneComposition.plain_iff
      (fun _ => invoke_iff (global:=global))).complete (zs:=zu) steps
    exact ⟨zt,bind_iff.mpr ⟨(v,j),u,zu,prep,calls⟩⟩

end JsProof.Test262.TemporalZoneBagComposition
