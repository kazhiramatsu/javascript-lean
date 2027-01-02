import JModelYieldSeries

/-!
The initial state is supplied by the source program and mode. Starting a fresh generator replaces the inactive frame. All subsequent calls use the exact preceding store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldControl
open Test262 Objects
open GeneratorControl (V Host)
open GeneratorPause (State)
open GeneratorNext (PlanFor memory)
open Flow (Runs)
open Flow.Linear (Code)
open GeneratorControlComposition (Fits engine)

variable {χ S A : Type} {c : Client χ S A} {prior s t : State χ S}
  {xs : List A} {seed : Option (State χ S)}

def start (c : Client χ S A) (seed : Option (State χ S)) (xs : List A) : PlanFor χ S Unit :=
  match seed with
  | some s => .write s (steps c closed xs)
  | none => .blocked "generator initialization"

theorem start_iff :
    Trace c.protocol.methods (start c seed xs) prior () t ↔
      ∃ s, seed = some s ∧ Full c s xs t := by
  cases seed with
  | none =>
    rw [execution,start]
    exact ⟨fun h => (by cases h),fun ⟨_,h,_⟩ => (by cases h)⟩
  | some s =>
    rw [execution,start,Runs.write_iff]
    constructor
    · intro h; exact ⟨s,rfl,execution.mpr h⟩
    · rintro ⟨_,eq,h⟩; cases eq; exact execution.mp h

theorem split_start {ys : List A} :
    Trace c.protocol.methods (start c seed (xs ++ ys)) prior () t ↔
      ∃ s u, seed = some s ∧ Part c s xs u ∧ Full c u ys t := by
  rw [start_iff]
  constructor
  · rintro ⟨_,eq,all⟩
    obtain ⟨u,left,right⟩ := append.mp all
    exact ⟨_,u,eq,left,right⟩
  · rintro ⟨s,u,eq,left,right⟩
    exact ⟨s,eq,append.mpr ⟨u,left,right⟩⟩

end JsProof.JSCert.Registered.YieldControl
