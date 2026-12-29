import ObjectExoticPrimitive

/-!
ECMA-262 §21.4.4.45. This built-in is generic over objects. It does
not check for [[DateValue]]. The default hint has string preference,
and neither invalid hints nor nonobjects reach a method lookup.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Dates.ToPrimitive
open Conversion
open Conversion.Exotic (argument)

def preference (hint : Value) : Option Hint :=
  if hint = argument none ∨ hint = argument (some .string) then some .string
  else if hint = argument (some .number) then some .number
  else none

variable {S : Type} {ops : Operations S} {h t : Heap S}
  {v hint : Value} {i : ObjectId} {out : Outcome S Value}

def run (ops : Operations S) (h : Heap S) (self hint : Value) : Option (Outcome S Value) :=
  match self with
  | .object i =>
    match preference hint with
    | some order => ordinary ops h i order
    | none => some (.typeError,h)
  | _ => some (.typeError,h)

inductive Steps (ops : Operations S) (h : Heap S) (hint : Value) :
    Value → Outcome S Value → Prop where
  | primitive : IsPrimitive x → Steps ops h hint x (.typeError,h)
  | bad : preference hint = none → Steps ops h hint (.object j) (.typeError,h)
  | methods : preference hint = some p → Ordinary ops h j p result →
    Steps ops h hint (.object j) result

theorem run_iff : run ops h v hint = some out ↔ Steps ops h hint v out := by
  constructor
  · intro ok
    cases v with
    | primitive | symbol => cases ok; exact .primitive trivial
    | object i =>
      unfold run at ok
      cases selected : preference hint with
      | none => rw [selected] at ok; cases ok; exact .bad selected
      | some p => rw [selected] at ok; exact .methods selected (ordinary_iff.mp ok)
  · intro proof
    cases proof with
    | primitive plain =>
      cases v with
      | object => cases plain
      | _ => rfl
    | bad bad => rw [run,bad]
    | methods pref steps => rw [run,pref]; exact steps.run

theorem unique {other} (a : Steps ops h hint v out) (b : Steps ops h hint v other) :
    out = other := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem preferred (ops : Operations S) (h : Heap S) (i : ObjectId) (order : Option Hint) :
    run ops h (.object i) (argument order) = ordinary ops h i (order.getD .string) := by
  cases order with
  | none => rfl
  | some p => cases p <;> rfl

theorem early (h : Heap S) (plain : IsPrimitive v) (hint : Value) :
    ∀ ops, run ops h v hint = some (.typeError,h) :=
  fun _ => run_iff.mpr (.primitive plain)

theorem unsupported (h : Heap S) (i : ObjectId) (bad : preference hint = none) :
    ∀ ops, run ops h (.object i) hint = some (.typeError,h) :=
  fun _ => run_iff.mpr (.bad bad)

theorem normal {x} (done : Steps ops h hint v (.normal x,t)) :
    IsPrimitive x ∧ ∃ i p, v = .object i ∧ preference hint = some p ∧
      Ordinary ops h i p (.normal x,t) := by
  cases done with
  | methods pref steps => exact ⟨steps.primitive,_,_,rfl,pref,steps⟩

end JsProof.Objects.Dates.ToPrimitive
