import Test262VariableHoistLayout

/-!
An ordinary Script gets all var bindings before the first assignment. An eval argument contributes no names to that first pass. A direct sloppy eval installs the new global only when invoked, with D = true.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableHoist
open Objects
open GeneratorMeta (key)

inductive Program where
  | script (checks : List (List Key)) (last : Layout)
  | delayed (first : Key) (name : String) (last : List Key)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Mode where
  | both | sloppy
  deriving Repr, DecidableEq, Lean.ToExpr

def family : Program → Mode
  | .script .. => .both
  | .delayed .. => .sloppy

def allReady (g : Object) : List (List Key) → Bool
  | [] => true
  | ks::rest => ready g ks && allReady g rest

def Passed (g : Object) (checks : List (List Key)) :=
  ∀ ks ∈ checks, observe ks g = success g

theorem allReady_iff {flag xs checks} :
    allReady (allocate flag xs) checks = true ↔ Passed (allocate flag xs) checks := by
  induction checks with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons ks rest ih =>
    rw [allReady,Bool.and_eq_true,ready_iff,ih]
    constructor
    · rintro ⟨bound,rest⟩ ys h
      cases h with
      | head => exact success_iff.mpr bound
      | tail _ hit => exact rest ys hit
    · intro h
      exact ⟨success_iff.mp (h ks (.head _)),fun ys hit => h ys (.tail ks hit)⟩

def duringEval (name : String) : Option Object := do
  guard (ScopeEval.instantiate false [[]] name = .caller)
  LexicalDynamic.declare {} (key name) true

theorem during_eval (name) :
    ScopeEval.Instantiated false [[]] name .caller ∧
    duringEval name = some (allocate true [key name]) :=
  ⟨ScopeEval.instantiated ..,rfl⟩

def check : Program → Bool
  | .script checks body => allReady (allocate false (declarations body)) checks
  | .delayed first name last => decide (first = key name) && ready (allocate true [key name]) last

def Observed : Program → Prop
  | .script checks body =>
    let g := allocate false (declarations body)
    Passed g checks ∧ execute body g = some (.normal (slot body),g)
  | .delayed first name last =>
    first = key name ∧ selfAssign first {} = some (.thrown reference,{}) ∧
    ScopeEval.Instantiated false [[]] name .caller ∧
    duringEval name = some (allocate true [key name]) ∧
    observe last (allocate true [key name]) = success (allocate true [key name])

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | script checks body =>
    exact ⟨fun h => ⟨allReady_iff.mp h,no_effect _ _⟩,fun h => allReady_iff.mpr h.1⟩
  | delayed first name last =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq,ready_iff]
    exact ⟨fun h => ⟨h.1,rfl,(during_eval name).1,(during_eval name).2,success_iff.mpr h.2⟩,
      fun h => ⟨h.1,success_iff.mp h.2.2.2.2⟩⟩

theorem performed_before {checks body} (ok : Observed (.script checks body))
    {ks x} (selected : ks ∈ checks) (assigned : x ∈ ks) :
    x ∈ declarations body ∧ (allocate false (declarations body)).own x =
      some (.data .undef true true false) := by
  have hit := success_iff.mp (ok.1 ks selected) x assigned
  exact ⟨hit,binding_iff.mpr hit⟩

theorem delayed_change (name) :
    selfAssign (key name) {} = some (.thrown reference,{}) ∧
    ∃ g, duringEval name = some g ∧ g.own (key name) = some (.fresh .undef) ∧
      selfAssign (key name) g = success g := by
  have h := (binding_iff (flag := true) (x := key name) (xs := [key name])).mpr (.head _)
  exact ⟨rfl,_,(during_eval _).2,h,self_bound h⟩

end JsProof.Test262.VariableHoist
