import JPreservationCatchExample

/-!
Two distinct fresh records retain both shadowing bindings. All initial
registers other than the new cells and allocation counter are preserved.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


def lookupBinding (store : T) (i : Nat) (key : T) :=
  getKey ((getKey (store.atN 1) (index i)).atN 0) key

structure Shadowed (start post : T) (n : Nat) (name : T) : Prop where
  next : Allocation post (n+2)
  objects : post.atN 0 = start.atN 0
  prior : ∀ i, i ≠ index n → i ≠ index (n+1) →
    getKey (post.atN 1) i = getKey (start.atN 1) i
  outer : lookupBinding post n name = pair fixedKey yes
  inner : lookupBinding post (n+1) name = pair fixedKey no
  distinct : index n ≠ index (n+1)

variable {s t k : T} {n : Nat}

theorem observed (a : Allocation s n) (name : T) : Shadowed s (twoStores s n name) n name := by
  let cell1 := envDecl (cell name yes)
  let cell2 := envDecl (cell name no)
  have first := a.env_alloc nilV cell1
  have next : Allocation (written s n name yes) (n+1) := first.2.1
  have second := next.env_alloc nilV cell2
  have ne : index n ≠ index (n+1) := fun e => Nat.ne_of_lt (Nat.lt_succ_self n) (index_inj.mp e)
  refine ⟨second.2.1,second.2.2.2.2.trans first.2.2.2.2,?_,?_,
    written_lookup next name no,ne⟩
  · exact fun i left right => (second.2.2.2.1 i right).trans (first.2.2.2.1 i left)
  · unfold lookupBinding
    have read : getKey ((twoStores s n name).atN 1) (index n) =
        getKey ((written s n name yes).atN 1) (index n) := second.2.2.2.1 _ ne
    rw [read]
    exact written_lookup a name yes

theorem Shadowed.changed (seen : Shadowed s t n k) (a : Allocation s n) : t ≠ s := by
  intro same
  have next := seen.next.counter
  rw [same,a.counter] at next
  have contradiction := index_inj.mp next
  omega

theorem Shadowed.advanced (seen : Shadowed s t n k) (a : Allocation s n) :
    t ≠ written s n k yes := by
  intro same
  have first : Allocation (written s n k yes) (n+1) := a.env_step _
  have next := seen.next.counter
  rw [same,first.counter] at next
  have contradiction := index_inj.mp next
  omega

variable {cfg : Input} {start : St} {cx : Ctx} {name : E .t_string} {abrupt : Bool}

theorem nested_checked (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK start.val) (hc : Context start.val cx.val)
    (alloc : Allocation start.val n) (key : Name name.val) (o : Out)
    (d : Execution.Derives cfg (.stat start cx (nested name abrupt) o)) :
    Certified (.stat start cx (nested name abrupt) o) start.val cx.val
      (twoStores start.val n name.val) (remaining cx.val abrupt) ∧
    Shadowed start.val (o.val.atN 0) n name.val := by
  have effect := nested_effect bridge hs hc alloc key abrupt
  have checked := effect.certify rfl rfl rfl d
  refine ⟨checked,?_⟩
  rw [effect.force (run d)]
  exact observed alloc _

theorem nested_no_rollback (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK start.val) (hc : Context start.val cx.val)
    (alloc : Allocation start.val n) (key : Name name.val) (o : Out)
    (d : Execution.Derives cfg (.stat start cx (nested name abrupt) o)) :
    o.val.atN 0 ≠ start.val ∧ o.val.atN 0 ≠ written start.val n name.val yes :=
  let observed := (nested_checked bridge hs hc alloc key o d).2
  ⟨observed.changed alloc,observed.advanced alloc⟩

end JsProof.JSCert.Typed.Invariant.Catch
