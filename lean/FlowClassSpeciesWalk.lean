import FlowClassSpeciesCallback

/-! Bounded depth-one flattening. A hole advances the source index
    only. A present slot may run user code and change the destination index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)

def measure (i : ObjectId) : ResultCode Nat :=
  next (load i Assign.lengthKey) fun x =>
    Flow.Coercion.transform (convert x) (Outcome.map ArraySearch.toLength)

theorem measured (i) : Implements machine (measure i) (fun h => SpeciesScripts.measure h i) :=
  chain (hooks_ok.base.get i Assign.lengthKey) fun x =>
    Flow.ObjectEffect.map (hooks_ok.base.convert x) (Outcome.map ArraySearch.toLength)

abbrev Accept := Nat → Nat → V → ResultCode Nat
def Places (p : Accept) (f : Place) : Prop :=
  ∀ pos i v, Implements machine (p pos i v) (fun h => f h pos i v)

def place (dest : ObjectId) : Accept := fun pos _ x =>
  if pos < ArraySearch.limit then
    Flow.Coercion.transform (define dest pos x) (Outcome.map fun _ => pos+1)
  else .done .typeError

theorem placed (dest) : Places (place dest) (SpeciesScripts.place dest) := by
  intro pos i x h a t
  dsimp only [place,SpeciesScripts.place]
  by_cases room : pos < ArraySearch.limit
  · rw [ite_eq_left room,ite_eq_left room]
    exact Flow.ObjectEffect.map (hooks_ok.create dest pos x) (Outcome.map fun _ => pos+1)
  rw [ite_eq_right room,ite_eq_right room]
  exact Implements.done _

def probe (src i : Nat) : ResultCode (Option V) :=
  Flow.IndexSearch.probe hooks.base .indexOf src i

theorem probed (src i) :
    Implements machine (probe src i) (fun h => ArraySearch.probe base .indexOf h src i) :=
  Flow.IndexSearch.probe_iff hooks_ok.base .indexOf src i

def walk (p : Accept) (src pos i : Nat) : Nat → ResultCode Nat
  | 0 => .done (.normal pos)
  | n+1 => next (probe src i) fun
    | none => walk p src pos (i+1) n
    | some x => next (p pos i x) fun j => walk p src j (i+1) n

variable {p : Accept} {f : Place}

theorem walk_iff (ok : Places p f) (src pos i n) :
    Implements machine (walk p src pos i n)
      (fun h => SpeciesScripts.walk f src h pos i n) := by
  induction n generalizing pos i with
  | zero => exact Implements.done _
  | succ n ih =>
    intro h a t
    rw [walk]
    refine chain
      (g := fun hit u => match hit with
        | none => SpeciesScripts.walk f src u pos (i+1) n
        | some x => (f u pos i x).bind fun step =>
          Outcome.bind step fun j s => SpeciesScripts.walk f src s j (i+1) n)
      (probed src i) ?_
    intro hit
    cases hit with
    | none => exact ih pos (i+1)
    | some x => exact chain (ok pos i x) fun j => ih j (i+1)

def bounded (p : Accept) (src pos len : Nat) : ResultCode Nat :=
  if len ≤ budget then walk p src pos 0 len else .blocked "flatten length"

theorem bounded_iff (ok : Places p f) (src pos len) :
    Implements machine (bounded p src pos len)
      (fun h => SpeciesScripts.bounded f src h pos len) := by
  intro h a t
  dsimp only [bounded,SpeciesScripts.bounded]
  by_cases room : len ≤ budget
  · rw [ite_eq_left room,ite_eq_left room]
    exact walk_iff ok src pos 0 len
  rw [ite_eq_right room,ite_eq_right room]
  exact Implements.blocked _

end JsProof.Test262.SpeciesScripts.SpeciesFlow
