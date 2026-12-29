import Test262DatePoisonBuild

/-!
A single non-Date object uses ToPrimitive with no preferred type.
After a second argument appears, Date converts numerically. The
ordinary fallback uses valueOf first in either case. The thrown error
and accumulated heap reach the assertion without invoking toString.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DatePoison
open Objects Objects.Dates
open GeneratorMeta (V)
open DateFailure (exception raised)
open Conversion (Hint)

variable {w t : State} {j f k n : Nat}

def ops (j f : ObjectId) : Conversion.Operations Nat :=
  {DateFailure.ops harness j f with
    get := fun h i key => get DateHook.inert h i key (.object i) 3}

def hint (single : Bool) : Option Hint := if single then none else some .number

def Raises (single : Bool) (w : State) (j f : ObjectId) :=
  Conversion.Exotic.Converts (ops j f) 0 w.heap (hint single) (.object j)
    (.throwValue (exception w),(raised harness w).heap)

theorem raises (pre : Ready w) (obj : Instance n w j f k) (single : Bool) :
    Raises single w j f := by
  have absent : Get DateHook.inert w.heap j (.symbol 0) (.object j) 3
      (.normal .undef,w.heap) :=
    ⟨_,.parent obj.node rfl rfl (.parent pre.parent rfl rfl
      (.missing pre.object rfl rfl)),.absent⟩
  have call : Get DateHook.inert w.heap j Conversion.valueOfKey (.object j) 3
      (.normal (.object f),w.heap) := ⟨_,.own obj.node rfl,.data⟩
  apply Conversion.Exotic.FromObject.fallback (method := .undef) (t := w.heap)
    (get_iff.mp absent) rfl
  have number : (hint single).getD .number = .number := by cases single <;> rfl
  rw [number]
  apply Conversion.Ordinary.thrown
  refine Conversion.Attempts.called (t := w.heap) (v := .object f)
    (out := (.throwValue (exception w),(raised harness w).heap)) (get_iff.mp call) ?_ ?_
  · exact decide_eq_true rfl
  · unfold ops DateFailure.ops
    dsimp only
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩]
    rfl

def coerce (single : Bool) (j f : ObjectId) (later : Coerce Nat) : Coerce Nat
  | .object i,w =>
    if i = j then
      match Conversion.Exotic.run (ops j f) 0 w.heap (hint single) (.object j) with
      | some (.throwValue ex,h) => some (.throwValue ex,{raised harness w with heap := h})
      | _ => none
    else later (.object i) w
  | v,w => numeric v w

theorem abrupt {single} (ran : Raises single w j f) (later : Coerce Nat) :
    coerce single j f later (.object j) w =
      some (.throwValue (exception w),raised harness w) := by
  rw [coerce,ite_eq_left rfl,Conversion.Exotic.run_iff.mpr ran]

theorem first_numbers (single : Bool) (j f : ObjectId) (later : Coerce Nat) (w : State)
    {ns : List Epoch} (safe : ns.all Epoch.safe = true) :
    Converts (coerce single j f later) (ns.map Epoch.value) w (.normal ns) w := by
  induction ns with
  | nil => exact .done
  | cons a xs ih =>
    rw [List.all_cons] at safe
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp safe
    have step : coerce single j f later a.value w = some (.normal a,w) := by
      have actual := numeric_exact ok w
      cases a <;> exact actual
    exact .more step (ih tail)

def Stopped (ns : List Epoch) (w : State) (j f : ObjectId) (tail : List V) :=
  let single := ns.isEmpty && tail.isEmpty
  Raises single w j f ∧
    (∀ later, Converts (coerce single j f later) (ns.map Epoch.value ++ .object j :: tail)
      w (.throwValue (exception w)) (raised harness w)) ∧
    DateFailure.Caught harness w (raised harness w) (exception w)

theorem stopped (pre : Ready w) (obj : Instance n w j f k) {ns : List Epoch}
    (safe : ns.all Epoch.safe = true) (tail : List V) : Stopped ns w j f tail := by
  let single := ns.isEmpty && tail.isEmpty
  have run := raises pre obj single
  exact ⟨run,fun later => (first_numbers single j f later w safe).thenThrow (abrupt run later) tail,
    (DateFailure.caught pre.error).1⟩

end JsProof.Test262.DatePoison
