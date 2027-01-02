import FlowTryLoopPath
import FlowTryFlowCall
import Test262JumpCatchRoute

/-!
An active loop removes its own continue target before the update.
Only the enclosing labelled statement consumes a matching break.
The routing layer preserves the state and the complete result slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpRoute
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryFlowComposition (Block Implements)
variable {S V : Type} {s t : S} {r u : TryFlow.Result V} {x : Block S V}
  {a : TryFlow.Action S V} {ls : List String} {name : String}

def finish (f : TryFlow.Result V → TryFlow.Result V) (x : Block S V) :=
  x.bind fun out => .done (f out)

theorem finish_iff {f : TryFlow.Result V → TryFlow.Result V} :
    Trace (finish f x) s r t ↔ ∃ u, Trace x s u t ∧ f u = r := by
  rw [finish,bind_iff]
  constructor
  · rintro ⟨u,w,path,close⟩
    obtain ⟨eq,rfl⟩ := done_iff.mp close
    exact ⟨u,path,eq⟩
  · rintro ⟨u,path,rfl⟩;exact ⟨u,t,path,done_iff.mpr ⟨rfl,rfl⟩⟩

def adapt (ls : List String) (x : Block S V) := finish (TryLoop.route ls) x

theorem adapt_eq (body : Implements x a) (ls : List String) :
    Implements (adapt ls x) (TryLoop.adapt ls a) := by
  intro s
  rw [adapt,finish,sequence,body,TryLoop.adapt]
  apply continue_eq
  rintro ⟨out,t⟩; rfl

theorem adapt_iff : Trace (adapt ls x) s r t ↔ ∃ u, Trace x s u t ∧ TryLoop.route ls u = r :=
  finish_iff

theorem resume (inside : name ∈ ls) {slot : Option V}
    (path : Trace x s (.next (some name) slot) t) :
    Trace (adapt ls x) s (.next none slot) t :=
  adapt_iff.mpr ⟨_,path,by rw [TryLoop.route,ite_eq_left (TryLoop.receives_iff.mpr inside)]⟩

theorem escape (outside : name ∉ ls) {slot : Option V}
    (path : Trace x s (.next (some name) slot) t) :
    Trace (adapt ls x) s (.next (some name) slot) t :=
  adapt_iff.mpr ⟨_,path,by rw [TryLoop.route,
    ite_eq_right (fun h => outside (TryLoop.receives_iff.mp h))]⟩

abbrev Item (S V : Type) := List String → Block S V

def label (name : String) (item : Item S V) : Item S V :=
  fun ls => finish (TryFlow.closeLabel name) (item (ls ++ [name]))

variable {item : Item S V} {orig : TryFlow.LabelledAction S V}

theorem label_eq (body : ∀ ls, Implements (item ls) (orig ls)) (name : String) (ls) :
    Implements (label name item ls) (TryFlow.withLabel name orig ls) := by
  intro s
  rw [label,finish,sequence,body,TryFlow.withLabel]
  apply continue_eq
  rintro ⟨out,t⟩; rfl

theorem label_iff : Trace (label name item ls) s r t ↔
    ∃ u, Trace (item (ls ++ [name])) s u t ∧ TryFlow.ClosedLabel name u r := by
  rw [label,finish_iff]
  exact exists_congr fun _ => and_congr Iff.rfl TryFlow.closeLabel_iff

theorem stopped {slot : Option V}
    (path : Trace (item (ls ++ [name])) s (.stop (some name) slot) t) :
    Trace (label name item ls) s (.normal slot) t :=
  label_iff.mpr ⟨_,path,.accepted⟩

theorem continuing {target : Option String} {slot : Option V}
    (path : Trace (item (ls ++ [name])) s (.next target slot) t) :
    Trace (label name item ls) s (.next target slot) t :=
  label_iff.mpr ⟨_,path,.next⟩

end JsProof.Test262.JumpRoute
