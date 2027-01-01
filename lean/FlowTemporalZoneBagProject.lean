import FlowTemporalZoneBagScript

/-!
Project concrete Flow traces back to the original relation on their
exact terminal world. No reachability or syntactic precondition is
needed for this implication.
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


theorem project_series {f g : TemporalInfinity.Step S A} {view : World S → Nat → A → Prop}
    {pos : Nat} {xs : List A}
    (ok : ∀ {x w t}, f x w t → g x w t) (run : Series f view w pos xs t) :
    Series g view w pos xs t := by
  induction run with
  | done => exact .done
  | next read one _ ih => exact .next read (ok one) ih

theorem project_walk {f g : TemporalOffset.Step S} {pos limit : Nat} {xs : List Text}
    (ok : ∀ {x w t}, f x w t → g x w t) (run : TemporalOffset.Walk f i limit w pos xs t) :
    TemporalOffset.Walk g i limit w pos xs t := by
  induction run with
  | done size => exact .done size
  | more size small item one _ ih => exact .more size small item (ok one) ih

theorem project_row (run : Iteration strict r k b i g x w t) : Step strict r k b i g x w t := by
  obtain ⟨v,j,u,hit,src,each⟩ := run
  exact ⟨v,j,u,hit,src,project_series called each⟩

theorem project_block (run : BlockRun strict r k b i g w t) : Execute strict r k b i g w t := by
  unfold BlockRun Loop at run
  unfold Execute
  dsimp only
  cases form : g.form <;> rw [form] at run
  · exact project_series project_row run
  · obtain ⟨a,u,lit,size,each⟩ := run
    exact ⟨a,u,lit,size,project_series project_row each⟩
  · obtain ⟨a,u,lit,walk⟩ := run
    exact ⟨a,u,lit,project_walk project_row walk⟩

theorem project_group (run : GroupRun strict r k q w t) : Run strict r k q w t := by
  obtain ⟨i,u,made,blocks⟩ := run
  obtain ⟨_,trace⟩ := (TemporalZoneComposition.plain_iff
    (fun _ => block_iff (global:={}))).complete (zs:=fun _ => none) blocks
  have kept := ((TemporalZoneComposition.plain_iff (fun _ => block_iff)).sound trace).2.heap
  exact ⟨i,u,made,project_series project_block blocks,(valid_peer made).later kept⟩

theorem project (ran : Trace (groups strict global r prog.kind prog.groups) w zs () t zt) :
    Executed strict r prog w t ∧ Preserved w zs t zt := by
  obtain ⟨steps,keep⟩ := groups_iff.sound ran
  exact ⟨⟨project_series project_group steps,keep.heap⟩,keep⟩

end JsProof.Test262.TemporalZoneBagComposition
