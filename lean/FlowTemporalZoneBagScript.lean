import FlowTemporalZoneBagStep

/-!
Compose rows into loops with their individual iteration semantics.
Peer preparation is outside the block sequence. Each group can be
appended after another, preserving the entire live world and the
current label table at the interface.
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


def block (strict : Bool) (global : Object) (r : Realm) (k : TemporalZoneBag.Kind)
    (b : Option Point) (i : ObjectId) (g : Block) : Plan S :=
  TemporalZoneComposition.loop r (row strict global r k b i g) g.xs g.form

def BlockRun (strict : Bool) (r : Realm) (k : TemporalZoneBag.Kind)
    (b : Option Point) (i : ObjectId) (g : Block) (w t : World S) :=
  Loop r (Iteration strict r k b i g) g.xs g.form w t

theorem block_iff : Models (S:=S) (block strict global r k b i g) (BlockRun strict r k b i g) :=
  TemporalZoneComposition.loop_iff (fun _ => row_iff)

def group (strict : Bool) (global : Object) (r : Realm) (k : TemporalZoneBag.Kind)
    (q : Group) : Plan S :=
  (prepare strict global r q.peer).bind fun i =>
    TemporalZoneComposition.plain (block strict global r k q.peer i) q.blocks

def GroupRun (strict : Bool) (r : Realm) (k : TemporalZoneBag.Kind)
    (q : Group) (w t : World S) :=
  ∃ i u, Prepared strict r w q.peer i u ∧
    Sequence (BlockRun strict r k q.peer i) q.blocks u t

theorem group_iff : Models (S:=S) (group strict global r k q) (GroupRun strict r k q) where
  sound := by
    intro w zs t zt run
    obtain ⟨i,u,zu,prep,rest⟩ := bind_iff.mp run
    obtain ⟨source,wu⟩ := prepare_sound prep
    obtain ⟨steps,ut⟩ := (TemporalZoneComposition.plain_iff (fun _ => block_iff)).sound rest
    exact ⟨⟨i,u,source,steps⟩,chain wu ut⟩
  complete := by
    rintro w zs t ⟨i,u,prep,steps⟩
    obtain ⟨zu,made⟩ := prepare_complete (global:=global) (zs:=zs) prep
    obtain ⟨zt,rest⟩ := (TemporalZoneComposition.plain_iff
      (fun _ => block_iff (global:=global))).complete (zs:=zu) steps
    exact ⟨zt,bind_iff.mpr ⟨i,u,zu,made,rest⟩⟩

def groups (strict : Bool) (global : Object) (r : Realm) (k : TemporalZoneBag.Kind)
    (all : List Group) : Plan S :=
  TemporalZoneComposition.plain (group strict global r k) all

theorem groups_iff {all : List Group} : Models (S:=S) (groups strict global r k all)
    (Sequence (GroupRun strict r k) all) :=
  TemporalZoneComposition.plain_iff (fun _ => group_iff)

theorem groups_append {as bs : List Group} :
    Trace (groups strict global r k (as ++ bs)) w zs () t zt ↔
    ∃ u zu, Trace (groups strict global r k as) w zs () u zu ∧
      Trace (groups strict global r k bs) u zu () t zt :=
  TemporalZoneComposition.plain_append

end JsProof.Test262.TemporalZoneBagComposition
