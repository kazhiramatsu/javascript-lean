import Test262TemporalTextCheck

/-!
Preserve the source declaration order and the actual receiver payload.
The outer array stores references to ordinary dense two- or three-element
arrays. Their indexed reads remain valid across all later allocations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalText
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

def Example.row (e : Example) : TemporalInvalid.Row :=
  match e.zone with
  | none => .pair e.arg e.description
  | some z => .triple e.arg z e.description

variable {S : Type} {r : Realm} {w t : World S} {p : Program} {i : ObjectId}

structure Stored (r : Realm) (w : World S) (p : Program) (i : ObjectId) : Prop where
  checked : TemporalInvalid.prepared p.action.site p.binding = true
  ready : TemporalInvalid.Shared r w p.action.site p.binding i
  value : ∀ b, p.binding = some b → w.internal i = b.input.evaluate

theorem Stored.preserved (s : Stored r w p i) (later : w.extendsHeap t) : Stored r t p i := by
  refine ⟨s.checked,s.ready.preserved later,?_⟩
  intro b binding
  obtain ⟨v,hit,_,_,node⟩ := s.ready (by
    have ok := s.checked
    rw [binding] at ok ⊢
    exact ok)
  exact (later.2 _ _ node).2.trans (s.value b binding)

theorem stored (r : Realm) (w : World S)
    (ok : TemporalInvalid.prepared p.action.site p.binding = true) :
    ∃ i t, TemporalInvalid.Setup r w p.binding i t ∧ Stored r t p i ∧ w.extendsHeap t := by
  obtain ⟨i,t,built,shared,pres⟩ := TemporalInvalid.setup r w ok
  refine ⟨i,t,built,⟨ok,shared,?_⟩,pres⟩
  intro b binding
  rw [binding] at built
  cases built with
  | bind made =>
    obtain ⟨v,hit,_,_,good⟩ := made
    exact good.2.2.2.1.trans hit.symm

inductive Initialize (r : Realm) (w : World S) (p : Program) :
    ObjectId → ObjectId → World S → Prop where
  | early {i a : ObjectId} {u v : World S} : p.early = true →
      TemporalInvalid.Setup r w p.binding i u →
      TemporalInvalid.Built r u (p.examples.map Example.row) a v → Initialize r w p i a v
  | late {i a : ObjectId} {u v : World S} : p.early = false →
      TemporalInvalid.Built r w (p.examples.map Example.row) a u →
      TemporalInvalid.Setup r u p.binding i v → Initialize r w p i a v

theorem initializeWorld (r : Realm) (w : World S)
    (ok : TemporalInvalid.prepared p.action.site p.binding = true)
    (bound : p.examples.length ≤ Arrays.maxLength) :
    ∃ i a t, Initialize r w p i a t ∧ Stored r t p i ∧
      TemporalInvalid.Dense t a (p.examples.map Example.row) ∧ w.extendsHeap t := by
  have small : (p.examples.map Example.row).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact bound
  cases early : p.early with
  | true =>
    obtain ⟨i,u,one,shared,pres⟩ := stored (p := p) r w ok
    obtain ⟨a,v,two,dense,kept⟩ := TemporalInvalid.build r u small
    exact ⟨_,_,_,.early early one two,shared.preserved kept,dense,World.append pres kept⟩
  | false =>
    obtain ⟨a,u,one,dense,pres⟩ := TemporalInvalid.build r w small
    obtain ⟨i,v,two,shared,kept⟩ := stored (p := p) r u ok
    exact ⟨_,_,_,.late early one two,shared,fun _ e => dense _ (World.append kept e),
      World.append pres kept⟩

end JsProof.Test262.TemporalText
