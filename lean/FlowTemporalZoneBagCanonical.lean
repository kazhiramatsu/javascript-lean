import FlowTemporalZoneBagFrames

/-!
A single successful fixture run suffices for arbitrary live realms,
global bindings, starting labels and Script modes. Each new stage
recomputes the call and writes its own intermediate objects. No
legacy post-state or candidate identity is passed to the VM.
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


theorem replay_row (live : State r k w) (src : Peer r w b i)
    (clean : Bare r₀ w₀) (anchor : Anchor r₀ b i₀)
    (old : Step mode r₀ k b i₀ g x w₀ t₀) :
    ∃ t, Iteration strict r k b i g x w t ∧ w.extendsHeap t := by
  obtain ⟨v,j₀,u₀,hit,entry,steps⟩ := old
  obtain ⟨j,u,built,peer,wu⟩ := reenter (strict:=strict) live src entry
  have bare := bare_later clean (enter_frame entry)
  have origin := entered_anchor anchor entry
  have each : TemporalInfinity.Along (Called strict r k v j x) g.items u :=
    replay_along (series_history call_frame steps)
      (fun oldExt call newExt => replay_call ((live.later wu).later newExt) (peer.later newExt)
        (bare_later bare oldExt) origin call)
  obtain ⟨t,calls,ut⟩ := TemporalInfinity.sequenceAt each 0
  exact ⟨t,⟨v,j,u,hit,built,calls⟩,World.append wu ut⟩

theorem replay_block (live : State r k w) (src : Peer r w b i)
    (clean : Bare r₀ w₀) (anchor : Anchor r₀ b i₀)
    (old : Execute mode r₀ k b i₀ g w₀ t₀) :
    ∃ t, BlockRun strict r k b i g w t ∧ w.extendsHeap t := by
  obtain ⟨past,small⟩ := loop_history (r:=r₀) (xs:=g.xs) (form:=g.form)
    (f:=Step mode r₀ k b i₀ g) step_frame old
  exact replay_loop (replay_along past
    (fun oldExt step newExt => replay_row (live.later newExt) (src.later newExt)
      (bare_later clean oldExt) anchor step)) small

theorem replay_group (live : State r k w) (clean : Bare r₀ w₀)
    (old : Run mode r₀ k q w₀ t₀) : ∃ t, GroupRun strict r k q w t ∧ w.extendsHeap t := by
  obtain ⟨_,_,entry,steps,_⟩ := old
  obtain ⟨i,u,made,peer,wu⟩ := remake (strict:=strict) live entry
  have bare := bare_later clean (prepared_frame entry)
  have each : TemporalInfinity.Along (BlockRun strict r k q.peer i) q.blocks u :=
    replay_along (series_history block_frame steps)
      (fun oldExt block newExt => replay_block ((live.later wu).later newExt) (peer.later newExt)
        (bare_later bare oldExt) (prepared_check entry).2 block)
  obtain ⟨t,blocks,ut⟩ := TemporalInfinity.sequenceAt each 0
  exact ⟨t,⟨i,u,made,blocks⟩,World.append wu ut⟩

theorem canonical (live : State r prog.kind w) (clean : Bare r₀ w₀)
    (old : Executed mode r₀ prog w₀ t₀) :
    ∃ t zt, Trace (groups strict global r prog.kind prog.groups) w zs () t zt ∧
      Executed strict r prog w t ∧ Preserved w zs t zt := by
  have each : TemporalInfinity.Along (GroupRun strict r prog.kind) prog.groups w :=
    replay_along (series_history group_frame old.1)
      (fun oldExt group newExt => replay_group (live.later newExt) (bare_later clean oldExt) group)
  obtain ⟨t,steps,_⟩ := TemporalInfinity.sequenceAt each 0
  obtain ⟨zt,ran⟩ := (groups_iff (global:=global)).complete (zs:=zs) steps
  exact ⟨t,zt,ran,project ran⟩

theorem unique {gs : List Group} {w' : World S} {zs' : Zones}
    (ran : Trace (groups strict global r k gs) w zs () t zt)
    (other : Trace (groups strict global r k gs) w zs () w' zs') : t = w' ∧ zt = zs' :=
  TemporalZoneComposition.fixed ran other

end JsProof.Test262.TemporalZoneBagComposition
