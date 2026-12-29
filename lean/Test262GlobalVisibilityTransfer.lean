import Test262GlobalVisibilityShape

/-!
The effectful walk emits exactly the same names in the same order as the read-only walk. Its witness records the body action for every iteration, including the last one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalVisibility
open JsProof.Values JsProof.Objects
open JsProof.Objects.ForIn

variable {S : Type}

inductive Sequence (action : Heap S → Text → Heap S → Prop) :
    Heap S → List Text → Heap S → Prop where
  | nil : Sequence action h [] h
  | cons : action h k t → Sequence action t ks u → Sequence action h (k::ks) u

variable {h t u : Heap S} {c : Cursor} {ks : List Text}

theorem Sequence.latest {action : Heap S → Text → Heap S → Prop}
    (s : Sequence action h ks t) (endKey : ks.getLast? = some key) :
    ∃ before, action before key t := by
  induction s with
  | nil => cases endKey
  | @cons h k mid ks t step more ih =>
    cases ks with
    | nil => cases endKey;cases more;exact ⟨h,step⟩
    | cons _ _ => exact ih endKey

theorem transfer {body : Body S} {allowed : Text → Prop} {invariant : Heap S → Prop}
    {action : Heap S → Text → Heap S → Prop}
    (w : Walk still h c ks t) (rel : Related h u) (ok : invariant u)
    (update : ∀ k v, allowed k → invariant v →
      ∃ z, body k v = some z ∧ Related v z ∧ invariant z ∧ action v k z)
    (safe : ∀ k ∈ ks, allowed k) :
    ∃ last, Walk body u c ks last ∧ Related h last ∧ invariant last ∧
      Sequence action u ks last := by
  induction w generalizing u with
  | done step => exact ⟨u,.done (rel.step step),rel,ok,.nil⟩
  | skip step _ ih =>
    obtain ⟨last,walk,stable,final,trace⟩ := ih rel ok safe
    exact ⟨last,.skip (rel.step step) walk,stable,final,trace⟩
  | @emit h c k next m ks t step change _ ih =>
    cases change
    obtain ⟨z,effect,shape,held,act⟩ := update k u (safe _ (.head _)) ok
    obtain ⟨last,walk,stable,final,trace⟩ :=
      ih (rel.trans shape) held (fun q mem => safe q (.tail _ mem))
    exact ⟨last,.emit (rel.step step) effect walk,stable,final,.cons act trace⟩

theorem transfer_total {body : Body S} {allowed : Text → Prop} {invariant : Heap S → Prop}
    {action : Heap S → Text → Heap S → Prop}
    (ends : Ends h (start i) fuel) (ok : invariant h)
    (update : ∀ k v, allowed k → invariant v →
      ∃ z, body k v = some z ∧ Related v z ∧ invariant z ∧ action v k z)
    (safe : ∀ k, Visible h (some i) k → allowed k) :
    ∃ ks last, Walk body h (start i) ks last ∧ Related h last ∧ invariant last ∧
      Sequence action h ks last ∧ ks.Nodup ∧
      ∀ key, key ∈ ks ↔ Visible h (some i) key := by
  obtain ⟨ks,read⟩ := ends
  have walk := sound read
  obtain ⟨_,unique,exactly⟩ := walk.exact i
  obtain ⟨last,run,rel,final,seq⟩ :=
    transfer walk (.refl _) ok update (fun k mem => safe k ((exactly k).mp mem))
  exact ⟨ks,last,run,rel,final,seq,unique,exactly⟩

end JsProof.Test262.GlobalVisibility
