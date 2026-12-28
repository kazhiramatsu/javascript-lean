import ObjectIteratorIndexedStep

/-!
A refinement of successful length and element operations preserves
the complete output of an array iterator request. No functional
extensionality and no equality on the callback closures is required.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Indexed
variable {S : Type}


structure Refines (a b : Ops S) : Prop where
  prototype : a.proto = b.proto
  length : ∀ {w i t}, a.length w i = some t → b.length w i = some t
  element : ∀ {w i n t}, a.element w i n = some t → b.element w i n = some t

variable {a b : Ops S} {w : World S} {out : Answer S}

theorem Selected.transfer {i n k item} (ok : Selected a i n w k item) (r : Refines a b) :
    Selected b i n w k item := by
  cases ok with
  | key => exact .key
  | value read => exact .value (r.element read)
  | entry read => rw [r.prototype];exact .entry (r.element read)

theorem Step.transfer (ok : Step a w out) (r : Refines a b) : Step b w out := by
  cases ok with
  | completed done => rw [r.prototype];exact .completed done
  | exhausted src size small over =>
    rw [r.prototype]
    exact .exhausted src (r.length size) small over
  | emit src size small lt pick =>
    rw [r.prototype]
    exact .emit src (r.length size) small lt (pick.transfer r)

theorem next_transfer (r : Refines a b) (ok : next a w = some out) :
    next b w = some out := step_iff.mpr ((step_iff.mp ok).transfer r)

theorem refine_trans {c : Ops S} (r : Refines a b) (s : Refines b c) : Refines a c where
  prototype := r.prototype.trans s.prototype
  length ok := s.length (r.length ok)
  element ok := s.element (r.element ok)

end Indexed

end JsProof.Objects.Iteration
