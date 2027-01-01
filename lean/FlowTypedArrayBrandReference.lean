import FlowDataViewBuffer
import FlowDataViewEvents
import FlowLinearOptional

/-!
Resolve each base first. The callee result preserves the original
receiver for a property call, and leaves a binding reference with
undefined as its implicit receiver. No arguments have run at this point.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayBrandComposition
open Objects Flow.Linear TypedArrayBrands
open DataViewFlow (Trace scriptPlan allocate buffer assignName)
variable {h t u : Store} {args more : List Atom} {actuals : List V} {v base : V}
  {r : Ref} {kind : Dispatch} {probe : Probe} {event : Observation}
  {s : Statement} {out : Option Observation} {xs ys p : TypedArrayBrands.Program}
  {es : List Observation} {strict : Bool}


def root (x : Root) : Code Store V :=
  .read fun h => fetch (h.lookup x.name) fun value =>
    if !x.prototype then .done value
    else Flow.Linear.require (value = Objects.Value.object abstractId) (.done (.object prototypeId))

theorem root_eq (x : Root) (h : Store) :
    effect (root x) h = do
      let value ← x.value h
      return (value,h) := by
  rw [root,effect,Root.value]
  cases h.lookup x.name with
  | none => rfl
  | some value =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind]
    split
    · rfl
    · rw [require_eq]
      cases (guard (value = Objects.Value.object abstractId) : Option Unit) <;> rfl

def resolveRef (r : Ref) : Code Store (Observation × V) :=
  (root r.base).bind fun base =>
    match r.member with
    | none => .done (.returned base,.undef)
    | some key => .read fun current =>
      fetch (property current base key) fun result => .done (result,base)

theorem reference_eq (r : Ref) (h : Store) :
    effect (resolveRef r) h = do
      let pair ← r.get h
      return (pair,h) := by
  rw [resolveRef,Flow.Linear.sequence,root_eq,Ref.get]
  cases r.base.value h with
  | none => rfl
  | some base =>
    dsimp only [Option.bind_eq_bind,Option.bind,pure]
    cases r.member with
    | none => rfl
    | some key =>
      dsimp only
      rw [effect]
      cases property h base key <;> rfl

theorem reference_iff :
    Trace (resolveRef r) h (event,base) t ↔ r.get h = some (event,base) ∧ t = h := by
  rw [Trace,trace_iff,reference_eq]
  constructor
  · intro ok
    obtain ⟨_,found,ran⟩ := Assign.bind_some_iff.mp ok
    cases ran
    exact ⟨found,rfl⟩
  · rintro ⟨found,rfl⟩
    rw [found]
    rfl

end JsProof.Test262.TypedArrayBrandComposition
