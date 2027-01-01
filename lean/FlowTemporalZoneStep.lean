import FlowTemporalZoneOutcome
import FlowTemporalZoneLoop
import FlowTemporalPath

/-!
Compose method resolution, time-zone conversion, observed outcome and
the chosen iteration form. Repeated blocks share the same updated
heap, slot table, symbol supply and label map.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneComposition
open Objects Objects.Temporal
open Values (Text Number)
open TemporalZone (Expected Form Action Zones)
open Objects.Temporal.ZoneString (Zone Verdict label)
open GeneratorMeta (V key ascii num)
open TemporalInvalid (text)
open Flow (Runs)
variable {S A B : Type} {w t u h : World S} {i j k n m : Nat}
  {zs zt zu : Zones} {r : TemporalInvalid.Realm} {strict : Bool} {global : Object}
  {x y : Text} {xs ys : List Text} {z : Zone}
open TemporalInfinity (Series Sequence ForEach Step element)
variable {body : A → Plan S} {act : Step S A} {as bs : List A}
open Objects.Temporal.ZoneString (Clock stamp)
open TemporalZone (Realm Block Program store)
variable {time : Clock} {kind : Now.Kind} {env : Realm} {a : Action} {block : Block}
  {p : TemporalZone.Program} {sample : ISO.Bounds.Stamp}


def action (strict : Bool) (global : Object) (time : Clock) (env : Realm)
    (r : TemporalInvalid.Realm) (kind : Now.Kind) (a : Action) (x : Text) : Plan S :=
  seq (lift (TemporalWorld.path strict global env.root env.method (TemporalNow.path kind.name)))
    (outcome strict global time env r kind a x)

theorem action_iff :
    Models (S:=S) (action strict global time env r kind a x)
      (TemporalZone.Step strict time env r kind a x) where
  sound := by
    intro w zs t zt run
    rw [action,lifted_step TemporalWorld.path_iff] at run
    obtain ⟨out,keep⟩ := outcome_iff.sound run.2
    exact ⟨⟨(TemporalNow.listed kind).1,run.1,out⟩,keep⟩
  complete := by
    rintro w zs t ⟨_,resolved,given⟩
    obtain ⟨zt,run⟩ := (outcome_iff (global:=global)).complete (zs:=zs) given
    refine ⟨zt,?_⟩
    rw [action,lifted_step TemporalWorld.path_iff]
    exact ⟨resolved,run⟩

def execute (strict : Bool) (global : Object) (time : Clock) (env : Realm)
    (r : TemporalInvalid.Realm) (b : Block) : Plan S :=
  loop r (action strict global time env r b.kind b.action) b.xs b.form

theorem execute_iff : Models (S:=S) (execute strict global time env r block)
    (TemporalZone.Execute strict time env r block) :=
  loop_iff (fun _ => action_iff)

def scriptCode (strict : Bool) (global : Object) (time : Clock) (env : Realm)
    (r : TemporalInvalid.Realm) (p : TemporalZone.Program) : Plan S :=
  plain (execute strict global time env r) p

theorem script_iff : Models (S:=S) (scriptCode strict global time env r p)
    (Sequence (TemporalZone.Execute strict time env r) p) :=
  plain_iff (fun _ => execute_iff)

theorem script_append {q : TemporalZone.Program} : Trace (scriptCode strict global time env r (p ++ q)) w zs () t zt ↔
    ∃ u zu, Trace (scriptCode strict global time env r p) w zs () u zu ∧
      Trace (scriptCode strict global time env r q) u zu () t zt :=
  plain_append

end JsProof.Test262.TemporalZoneComposition
