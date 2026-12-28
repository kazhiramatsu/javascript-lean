import Test262IteratorResizeCallbackCalls

/-!
An initial Fill and one allowed resize give two physical images.
The phase is determined by the length of the callback log, never by
the loop position. Every read, for either byte order, projects to the
current single-byte or multi-byte representation of the chosen element.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)

def phase (before after : Block) (h : Memory) :=
  if h.extra.resized then after else before

structure Physical (c : Case) (e : Element) (le : Bool) (before after : Block) : Prop where
  original : Image e le (written 4) before
  change : Resizable.Resize 0 before (c.change.size*e.bytes) true (true,after)
  updated : Image e le ((written 4).after c.change.size) after

variable {c : Case} {e : Element} {le : Bool} {before after : Block} {h : Memory}

theorem Physical.image (both : Physical c e le before after) (h : Memory) :
    Image e le (c.plan.atState h.extra) (phase before after h) := by
  rw [phase,Plan.atState]
  cases h.extra.resized with
  | false => exact both.original
  | true => exact both.updated

theorem Physical.length (both : Physical c e le before after) (h : Memory) :
    (c.ops (format e).big).base.get h owner lengthKey =
      some (.normal (ArrayFrom.index
        ((c.view.region.record e (phase before after h)).length.getD 0)),h) :=
  numeric (p:=c.plan) (both.image h)

theorem Physical.probe (both : Physical c e le before after) (h : Memory)
    {k : Nat} (small : k < Arrays.maxLength) :
    ArraySearch.probe (c.ops (format e).big).base c.method.probe h owner k =
      some (.normal (selected c.method
        (concrete c.view.region e le (phase before after h) k)),h) :=
  exact_read (p:=c.plan) _ (both.image h) small

theorem Physical.callback (both : Physical c e le before after) {arg out}
    (done : (c.ops (format e).big).invoke h arg = some out) :
    ∃ cell datum, c.handler.cell arg.args = some cell ∧ normalize cell = some datum ∧
      out.1 = .normal (c.handler.answer.value (format e).big cell) ∧
      out.2.extra.logRev = datum::h.extra.logRev ∧
      (if h.extra.resized = false ∧ h.extra.logRev.length + 1 = c.change.after then
        Resizable.Resize 0 (phase before after h) (c.change.size*e.bytes) true
          (true,phase before after out.2)
       else phase before after h = phase before after out.2) := by
  obtain ⟨x,d,_,read,normal,rfl⟩ := handled (f:=c.handler) (u:=c.change) done
  refine ⟨x,d,read,normal,rfl,rfl,?_⟩
  split
  · next due =>
    have changed := ((when_changed h.extra c.change d).mpr due).1
    rw [phase,phase]
    dsimp only
    rw [due.1,changed]
    exact both.change
  · next no =>
    have stable : (h.extra.push c.change d).resized = h.extra.resized := by
      cases old : h.extra.resized with
      | true => rw [State.push,old];rfl
      | false =>
        exact Bool.eq_false_iff.mpr (fun yes =>
          no ((when_changed _ _ _).mp ⟨yes,old⟩))
    rw [phase,phase]
    dsimp only
    rw [stable]

theorem physical {mem} (ok : c.change.size ≤ 8)
    (writes : Fill e le 4 4 zeros mem) :
    ∃ after, Physical c e le (extent e 4 mem) after := by
  have image := writes.image (by decide)
  obtain ⟨_,change,updated⟩ := image.change ok
  exact ⟨_,image,change,updated⟩
end JsProof.Test262.IteratorResizeCallback
