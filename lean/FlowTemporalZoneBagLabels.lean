import FlowTemporalZoneBagScript

/-!
The peer metadata used to copy an argument comes from the same
zone string as its stored physical label. Track it across the
complete block sequence and within dynamic rows.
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


structure Tagged (r : Realm) (b : Option Point) (i : ObjectId) (w : World S) (zs : Zones) : Prop where
  ready : Peer r w b i
  label : ∀ p, b = some p → zs i = some p.zone

theorem tag_later (src : Tagged r b i w zs) (kept : Preserved w zs t zt) : Tagged r b i t zt := by
  refine ⟨src.ready.later kept.heap,?_⟩
  intro p eq
  obtain ⟨_,_,_,_,node⟩ := (src.ready p eq).1
  exact (kept.labels _ _ node).trans (src.label p eq)

theorem prepare_tag (ran : Trace (prepare strict global r b) w zs i t zt) :
    Tagged r b i t zt := by
  refine ⟨valid_peer (prepare_sound ran).1,?_⟩
  intro p eq
  cases eq
  rw [prepare,lifted_step TemporalWorld.path_iff,lifted_step ensure_iff,
    lifted_step ensure_iff,bind_iff] at ran
  obtain ⟨_,_,_,_,_,_,made,next⟩ := ran
  rw [lifted_step TemporalTransferComposition.binding_iff,return_iff] at next
  obtain ⟨_,rfl,rfl,rfl⟩ := next
  rw [(allocate_iff.mp made).2,TemporalZone.store,ite_eq_left rfl]
  rfl

theorem start_tag (outer : Tagged r b i w zs)
    (ran : Trace (start strict global r k b i g x) w zs (v,j) u zu) :
    Tagged r v j u zu := by
  unfold start at ran
  split at ran
  · rw [TemporalZoneComposition.Trace,Flow.Counter.trace_iff] at ran;cases ran
  · split at ran
    · obtain ⟨_,_,_,prep,done⟩ := bind_iff.mp ran
      obtain ⟨eq,rfl,rfl⟩ := return_iff.mp done
      cases eq
      exact prepare_tag prep
    · obtain ⟨eq,rfl,rfl⟩ := return_iff.mp ran
      cases eq
      exact outer

theorem row_tag (outer : Tagged r b i w zs)
    (ran : Trace (row strict global r k b i g x) w zs () t zt) :
    ∃ v j, runPeer k b g.dynamic x = some v ∧ Tagged r v j t zt := by
  obtain ⟨⟨v,j⟩,u,zu,entry,calls⟩ := bind_iff.mp ran
  have keep := ((TemporalZoneComposition.plain_iff (fun _ => invoke_iff)).sound calls).2
  exact ⟨v,j,(start_sound entry).1,tag_later (start_tag outer entry) keep⟩

theorem group_tag (ran : Trace (group strict global r k q) w zs () t zt) :
    ∃ i, Tagged r q.peer i t zt := by
  obtain ⟨i,u,zu,entry,calls⟩ := bind_iff.mp ran
  have keep := ((TemporalZoneComposition.plain_iff (fun _ => block_iff)).sound calls).2
  exact ⟨i,tag_later (prepare_tag entry) keep⟩

end JsProof.Test262.TemporalZoneBagComposition
