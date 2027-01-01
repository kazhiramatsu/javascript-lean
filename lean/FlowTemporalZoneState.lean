import FlowComponent
import FlowCounterCompose
import FlowTemporalWorld
import Test262TemporalZone

/-!
Model zone labels as an independent state component, retaining the
entire Temporal world. Ordinary object operations are embedded with a
lens that cannot read or change this extra component.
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


abbrev State (S : Type) := World S × Zones
abbrev Code (S A : Type) := Flow.Counter.Code (State S) A
abbrev Plan (S : Type) := Code S Unit
abbrev Trace (f : Code S A) (w : World S) (zs : Zones) (answer : A) (t : World S) (zt : Zones) :=
  Flow.Counter.Trace f (w,zs) answer (t,zt)

def part : Flow.Component (World S) Empty Unit (State S) Empty Unit where
  view := Prod.fst
  put := fun a t => (t,a.2)
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := Empty.elim
  pack := id
  unpack := some
  roundtrip := fun _ => rfl

theorem fits : (part (S:=S)).Fits TemporalWorld.system Flow.Counter.system :=
  ⟨fun q => Empty.elim q,fun q => Empty.elim q⟩

def lift (op : TemporalWorld.Code S A) : Code S A := part.lift id op

theorem lift_iff {op : TemporalWorld.Code S A} {x : A} :
    Trace (lift op) w zs x t zt ↔ Runs TemporalWorld.system op w x t ∧ zs = zt := by
  rw [Trace,Flow.Counter.trace_iff,lift,fits.runs_iff]
  exact and_congr Iff.rfl ⟨fun eq => (Prod.mk.inj eq).2,fun eq => by cases eq;rfl⟩

def seq (step : Plan S) (next : Code S A) : Code S A := Flow.Counter.seq step next

theorem seq_iff {step : Plan S} {next : Code S A} {x : A} :
    Trace (seq step next) w zs x t zt ↔
      ∃ u zu, Trace step w zs () u zu ∧ Trace next u zu x t zt := by
  rw [Trace,seq,Flow.Counter.seq_iff]
  exact ⟨fun ⟨⟨u,a⟩,h⟩ => ⟨u,a,h⟩,fun ⟨u,a,h⟩ => ⟨(u,a),h⟩⟩

theorem bind_iff {op : Code S A} {next : A → Code S B} {x : B} :
    Trace (op.bind next) w zs x t zt ↔
      ∃ answer u zu, Trace op w zs answer u zu ∧ Trace (next answer) u zu x t zt := by
  rw [Trace,Flow.Counter.bind_iff]
  exact ⟨fun ⟨ans,⟨u,a⟩,h⟩ => ⟨ans,u,a,h⟩,fun ⟨ans,u,a,h⟩ => ⟨ans,(u,a),h⟩⟩

def Executes (step : Plan S) (w : World S) (zs : Zones) (t : World S) :=
  ∃ zt, Trace step w zs () t zt

theorem fixed {step : Plan S} (one : Trace step w zs () t zt) (two : Trace step w zs () u zu) :
    t = u ∧ zt = zu :=
  Prod.mk.inj (Flow.Counter.unique one two).2

end JsProof.Test262.TemporalZoneComposition
