import JSourceNestedSpelling

/-!
The public decision deliberately excludes private allocations. Inspecting
the raw final state recovers every spelling. Even the object store and
counter together suffice. This also distinguishes reversed allocation
orders when the original list and its reverse have different spellings.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Nested
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

theorem recover_heap {s t : T} {fns : List Pipe.Ref}
    (a : Pipe.Resident s fns ps) (b : Pipe.Resident t fns qs)
    (same : s.atN 0 = t.atN 0) : ps.map Package.text = qs.map Package.text := by
  have unchanged : Pipe.Preserved s t := by
    intro k _
    unfold getObj
    rw [same]
  exact recover (a.preserve unchanged) b

theorem Evaluated.recover (a : Evaluated cfg st cx n ps x after)
    (b : Evaluated cfg st cx n qs x other)
    (heap : after.val.atN 0 = other.val.atN 0) (clock : after.val.atN 2 = other.val.atN 2) :
    ps.map Package.text = qs.map Package.text := by
  rw [a.counter.counter,b.counter.counter,index_inj] at clock
  have equal : ps.length = qs.length := by omega
  obtain ⟨_,l⟩ := a.order
  obtain ⟨_,r⟩ := b.order
  have stored := l.closures.2
  rw [equal] at stored
  exact recover_heap stored r.closures.2 heap

theorem internal_iff (entry : Entry st cx n x) (a : Executes cfg st cx left after y)
    (b : Executes cfg st cx right other z) :
    (after.val.atN 0 = other.val.atN 0 ∧ after.val.atN 2 = other.val.atN 2) ↔ left = right := by
  have ⟨ps,l,_⟩ := a
  have ⟨qs,r,_⟩ := b
  have first := (outcome a entry l).2
  constructor
  · rintro ⟨heap,clock⟩
    rw [(binding l).1,(binding r).1]
    exact first.recover (outcome b entry r).2 heap clock
  · rintro rfl
    obtain ⟨rfl,_⟩ := (first.exact l _ _).mp b
    exact ⟨rfl,rfl⟩

theorem whole_state_iff (entry : Entry st cx n x) (a : Executes cfg st cx left after y)
    (b : Executes cfg st cx right other z) :
    after = other ↔ left = right := by
  constructor
  · rintro rfl
    exact (internal_iff entry a b).mp ⟨rfl,rfl⟩
  · rintro rfl
    have ⟨_,parsed,_⟩ := a
    exact (((outcome a entry parsed).2.exact parsed _ _).mp b).1.symm

theorem different_order (h : Evaluated cfg st cx n ps x after)
    (launch : Pipe.Session cfg st n ps recv x mid other)
    (nonpalindrome : (ps.map Package.text).reverse ≠ ps.map Package.text) :
    after.val.atN 0 ≠ other.val.atN 0 := by
  intro same
  obtain ⟨_,ordered⟩ := h.order
  have live := resident_reverse ordered.closures.2
  rw [List.reverse_reverse] at live
  apply nonpalindrome
  rw [← List.map_reverse]
  exact recover_heap live launch.closures.2 same

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.recover_heap
#print axioms JsProof.JSCert.Source.Nested.Evaluated.recover
#print axioms JsProof.JSCert.Source.Nested.internal_iff
#print axioms JsProof.JSCert.Source.Nested.whole_state_iff
#print axioms JsProof.JSCert.Source.Nested.different_order
