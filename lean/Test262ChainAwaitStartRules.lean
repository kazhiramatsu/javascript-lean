import Test262ChainAwait
import Test262PromiseSpecTheorems
import Test262AsyncEdgeComplete

/-!
A saved optional reference crosses Await together with the pinned
receiver. A property or argument of a nullish base cannot schedule
a second Await, even if the discarded expression would reject.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.ChainAwait
open Async (Outcome unitResult)

open Values (Datum)
abbrev Actions := List (AsyncEdge.Op Tag)

inductive Block (i : Nat) (d : Data) (a : Probe) (rest : List Probe) (ending : Option Skipped) :
    Data → Actions → Prop
  | awaitExpr {k v h token} : beginExpr d.heap a.site = some (k,v,h) → encode h v = some token →
      Block i d a rest ending {d with heap := h}
        [.alloc,.settle i (.fulfilled token),.on i (.resume k a.expected rest ending)]

theorem block_iff {i d a rest ending t ops} :
    block i d a rest ending = some (t,ops) ↔ Block i d a rest ending t ops := by
  constructor
  · intro h
    obtain ⟨⟨_,_,_⟩,initial,h⟩ := AsyncEdge.bind_some h
    obtain ⟨_,encoded,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .awaitExpr initial encoded
  · rintro ⟨initial,encoded⟩
    rw [block,initial]
    dsimp only [bind,Option.bind]
    rw [encoded]
    rfl

inductive Start : Program → Data → Actions → Prop
  | helper {p : Checks} {d ops} :
      Block 1 {heap := initial p.hasFn} p.first p.rest p.ending d ops →
      Start (.helper p) d (.alloc :: (ops ++ [.alloc,.on 0 (.report false)]))
  | receiver {x e} : Start (.receiver x e) {heap := (fromThis (.object native.1)).2}
      [.alloc,.settle 0 (.fulfilled (.scalar (.number (.ofNat x)))),
       .alloc,.on 0 .leave,.alloc,.on 1 (.verify e),.alloc,.on 2 (.report true)]

theorem start_iff {p s ops} : start p = some (s,ops) ↔ Start p s ops := by
  constructor
  · intro h
    cases p with
    | helper =>
      rw [start] at h
      obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
      cases h
      exact .helper (block_iff.mp step)
    | receiver => cases h; exact .receiver
  · intro h
    cases h with
    | helper step => rw [start,block_iff.mpr step]; rfl
    | receiver => rfl

inductive Close (s : Data) : Option Skipped → Data → Actions → Prop
  | endHelper : Close s none s [.settle 0 unitResult]
  | skipped {e : Skipped} : Harness.same .undef e.expected = true →
      Close s (some e) (note s .undef e.expected) [.settle 0 unitResult]
  | wrong {e : Skipped} : Harness.same .undef e.expected = false →
      Close s (some e) (note s .undef e.expected) [.settle 0 (.rejected (.testError 0))]

theorem close_iff {s ending t ops} : close s ending = some (t,ops) ↔ Close s ending t ops := by
  constructor
  · intro h
    cases ending with
    | none => cases h; exact .endHelper
    | some e =>
      rw [closes] at h
      cases eq : Harness.same .undef e.expected <;> rw [eq] at h <;> cases h
      · exact .wrong eq
      · exact .skipped eq
  · intro h
    cases h with
    | endHelper => rfl
    | skipped eq | wrong eq => rw [closes,eq]; rfl

end JsProof.Test262.ChainAwait
