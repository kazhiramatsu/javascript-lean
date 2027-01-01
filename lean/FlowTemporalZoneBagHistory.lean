import FlowTemporalZoneBagProject
import FlowTemporalZoneBagReenter

/-!
Collect a witness for each actual action in a prior sequence,
recording extension from the sequence's input world. This applies
even when the old intermediate Duration heap is noncanonical.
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


open TemporalInfinity (Along)
open TemporalInvalid (Row Elements)

def History (f : TemporalInfinity.Step S A) (xs : List A) (w t : World S) :=
  w.extendsHeap t ∧ ∀ a, a ∈ xs → ∃ u v, w.extendsHeap u ∧ f a u v

theorem begin_history {f : TemporalInfinity.Step S A} {xs : List A}
    (ext : w.extendsHeap u) (next : History f xs u t) : History f xs w t := by
  refine ⟨World.append ext next.1,?_⟩
  intro a mem
  obtain ⟨v,h,uv,step⟩ := next.2 a mem
  exact ⟨v,h,World.append ext uv,step⟩

theorem next_history {f : TemporalInfinity.Step S A} {a : A} {xs : List A}
    (ext : w.extendsHeap u) (one : f a w u) (next : History f xs u t) :
    History f (a :: xs) w t := by
  have tail := begin_history ext next
  refine ⟨tail.1,?_⟩
  intro y mem
  cases mem with
  | head => exact ⟨w,u,World.unchanged _,one⟩
  | tail _ after => exact tail.2 _ after

theorem series_history {step : TemporalInfinity.Step S A} {view : World S → Nat → A → Prop}
    {xs : List A} {pos : Nat}
    (ext : ∀ {x u t}, step x u t → u.extendsHeap t)
    (run : Series step view w pos xs t) : History step xs w t := by
  induction run with
  | done => exact ⟨World.unchanged _,fun _ bad => nomatch bad⟩
  | next _ first _ ih => exact next_history (ext first) first ih

theorem walk_history {step : TemporalOffset.Step S} {i n pos : Nat} {xs : List Text}
    (ext : ∀ {x u t}, step x u t → u.extendsHeap t)
    (run : TemporalOffset.Walk step i n w pos xs t) : History step xs w t := by
  induction run with
  | done => exact ⟨World.unchanged _,fun _ bad => nomatch bad⟩
  | more _ _ _ first _ ih => exact next_history (ext first) first ih

theorem lengths {xs : List Row} {vs : Arrays.Slots} (run : Elements r w xs vs t) :
    vs.length = xs.length := by
  induction run with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem size {vs : Arrays.Slots} {o : Object}
    (lit : Arrays.literal (some r.arrayProto) vs = some o) :
    vs.length ≤ Arrays.maxLength := by
  rw [Arrays.literal] at lit
  split at lit
  · assumption
  · cases lit

theorem loop_history {f : TemporalOffset.Step S} {form : Form} {xs : List Text}
    (ext : ∀ {x u t}, f x u t → u.extendsHeap t)
    (run : Loop r f xs form w t) :
    History f xs w t ∧ (form ≠ .standalone → xs.length ≤ Arrays.maxLength) := by
  cases form with
  | standalone => exact ⟨series_history ext run,fun ne => False.elim (ne rfl)⟩
  | each =>
    obtain ⟨_,_,⟨o,lit,_,rfl⟩,_,steps⟩ := run
    have bound := size (r:=r) lit
    rw [List.length_map,List.length_map] at bound
    exact ⟨begin_history (World.push_preserves _ _ _) (series_history ext steps),fun _ => bound⟩
  | forOf =>
    obtain ⟨_,_,lit,walk⟩ := run
    refine ⟨begin_history (TemporalInvalidComposition.array_preserves lit) (walk_history ext walk),?_⟩
    obtain ⟨_,_,_,built,ok,_⟩ := lit
    have bound := size (r:=r) ok
    rw [lengths built,List.length_map] at bound
    exact fun _ => bound

end JsProof.Test262.TemporalZoneBagComposition
