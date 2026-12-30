import ObjectIntlLocaleResolve

/-!
Link locale predicates to heap operations. A dense slice with start
zero gets a fresh allocation. Reading its sorted keys leaves the original
source untouched. The caller supplies the ordinary fresh realm and the
two method-matching functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLookup
open Values (Text)
open Intl.Options (ascii)
open LocaleNumerals (values)
open Filter (Choice)

def Match.test (m : Match) (r : Request) : Filter.Match :=
  fun method tag => decide (tag = r.raw) && (m.choose r method).isSome

structure Matched (m : Match) (r : Request) (c : Choice) : Prop where
  evaluated : ∀ h, Filter.Applied h c [r.raw] (m.test r)
  returned : ∀ h, Filter.applyFilter .plain (c.input h) (c.caller h) [r.raw] (m.test r) =
    some (Canonical.normal 5 (c.ready h) (m.filtered r c))

theorem evaluated (m : Match) (r : Request) (c : Choice) : Matched m r c := by
  have done (h) := Filter.applied (xs:=[r.raw]) h c (m.test r)
    (show 1 ≤ Arrays.maxLength by decide)
  exact ⟨done,fun h => (done h).result⟩

def PairCopies (xs : List Text) : Prop :=
  ∀ (S : Type) (f : Arrays.Factory S) (h : Heap S),
    ∃ i t j u, Enumerate.Created f h (values xs) i t ∧
      Enumerate.Created f t (values xs) j u ∧ i ≠ j ∧
      ∃ o, t.node i = some o ∧ u.node i = some o

theorem sliced {xs} (made : ArrayResult xs) : PairCopies xs := by
  intro S f h
  obtain ⟨i,t,_,original⟩ := made S f h
  obtain ⟨j,u,_,copy⟩ := made S f t
  obtain ⟨o,hit,_⟩ := original.shape
  refine ⟨i,t,j,u,original,copy,?_,o,hit,copy.preserves hit⟩
  intro eq
  have free := copy.fresh
  rw [←eq,hit] at free
  cases free

structure Accepted (d : Data) (r : Request) (v : Text) : Prop where
  supplied : ∀ (S : Type) (h : Heap S) (call : Calls S),
    let i := h.nodes.length
    let t := (h.allocate (input v)).2
    Get call t i coKey (.object i) 1 (.normal (Locales.text v),t)
  selected : resolve d r v = some (output r.base.name v)
  read : ∀ (S : Type) (h : Heap S) (call : Calls S),
    let i := h.nodes.length
    let t := (h.allocate (output r.base.name v)).2
    Get call t i coKey (.object i) 1 (.normal (Locales.text v),t)

theorem accepted {d r} (act : Active d r) {e v} (hit : v ∈ d.co r e) : Accepted d r v :=
  ⟨fun _ _ _ => option_get ..,(resolved act hit).1,fun _ _ _ => result_get ..⟩

end JsProof.Objects.Intl.LocaleLookup
