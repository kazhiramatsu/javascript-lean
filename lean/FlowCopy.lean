import FlowTransfer
import FlowFrames

/-!
Reusable copy rules. The source may alias the target. The second key
is looked up in the state after the first write. A failed write keeps
the prefix and all effects of the failure itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Transfer
open Objects (Descriptor Object Search)

variable {m : Module} {sys : Machine} {s t u : World} {i j : Nat}
  {a b : Object} {k q : Key} {before v x y : Val} {e c w d : Bool}

theorem one_key
    (source : Own m s.heap j b k (.data v w true d)) (order : b.ownKeys = [k])
    (target : Own m s.heap i a k (.data before true e c)) :
    Runs sys (assign m (.object i) [.object j]) s (.ok (.object i))
      {s with heap := updateOwn s.heap i a k (.data v true e c)} := by
  have snapshot := keys (sys := sys) (s := s) source.ordinary source.regular source.node
  rw [order] at snapshot
  have lookup := own (sys := sys) (s := s) source.ordinary source.regular source.node k
  rw [source.field] at lookup
  refine assign_iff.mpr ⟨rfl,?_⟩
  exact .next snapshot (.next lookup (.next (Own.read (s := s) source)
    (.next (write (Own.write (s := s) target v)) .done)))

theorem two_keys
    {a₁ a₂ b₁ b₂ : Bool} {post : Object} {err : Abrupt}
    (src : Own m s.heap j b k (.data x a₁ true a₂)) (order : b.ownKeys = [k,q])
    (first : Runs sys (Act.writeAt m i k x) s (.ok x) u)
    (next : Own m u.heap j post q (.data y b₁ true b₂))
    (last : Runs sys (Act.writeAt m i q y) u (.error err) t) :
    Runs sys (assign m (.object i) [.object j]) s (.error err) t := by
  have snapshot := keys (sys := sys) (s := s) src.ordinary src.regular src.node
  rw [order] at snapshot
  have lookup := own (sys := sys) (s := s) src.ordinary src.regular src.node k
  rw [src.field] at lookup
  have current := own (sys := sys) (s := u) next.ordinary next.regular next.node q
  rw [next.field] at current
  refine assign_iff.mpr ⟨rfl,?_⟩
  refine .next snapshot (.next lookup (.next ?_ (.next (write first)
    (.next current (.next ?_ (.abrupt (write_error last)))))))
  · exact src.read
  · exact next.read

theorem readonly_second
    {a₁ a₂ b₁ b₂ e₂ c₂ : Bool} {old : Val}
    (src : Own m s.heap j b k (.data x a₁ true a₂)) (order : b.ownKeys = [k,q])
    (target : Own m s.heap i a k (.data before true e c))
    (ne : q ≠ k)
    (next : Own m s.heap j b q (.data y b₁ true b₂))
    (refusal : Own m s.heap i a q (.data old false e₂ c₂)) :
    Runs sys (assign m (.object i) [.object j]) s (.error .typeError)
      {s with heap := updateOwn s.heap i a k (.data x true e c)} := by
  let d := Descriptor.data x true e c
  let u := {s with heap := updateOwn s.heap i a k d}
  obtain ⟨_,read⟩ := target.keep d ne next
  obtain ⟨_,refuse⟩ := target.keep d ne refusal
  exact two_keys src order (target.write (s := s) x) read (refuse.readonly (s := u) y)

end JsProof.Flow.Transfer
