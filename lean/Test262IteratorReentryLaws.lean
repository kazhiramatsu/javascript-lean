import Test262IteratorReentryCall

/-!
The nested call and the outer call select the same arbitrary
in-bounds key. Both leave the successor index stored. Under the
2025 generator interpretation the inner resume instead throws and
the outer resume propagates the failure, completing the generator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorReentry
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)

def bound (c : Context) := ArraySearch.toLength (ArraySearch.truncate c.length)

theorem quiet {c w i n t}
    (ok : (engine c (guardedBody c)).length w i = some (n,t)) :
    n = bound c ∧ t = w := by
  obtain ⟨_,ran,rfl,_⟩ := measured ok
  obtain ⟨_,called,_⟩ := accessed ran
  obtain ⟨_,_,eq⟩ := unpack called
  cases eq
  exact ⟨rfl,rfl⟩

theorem nested_key {c w z}
    (valid : w.cursor.source = some c.owner) (k : w.cursor.kind = .key)
    (has : w.cursor.index < bound c)
    (ok : inside c w = some (.normal (.primitive (.number c.length)),z)) :
    z.cursor.index = w.cursor.index + 1 ∧
      z.heap.extra.read "nestedKey" = some (Indexed.number w.cursor.index) := by
  obtain ⟨j,t,v,step,seen,_,eq,saved⟩ := recursion ok
  obtain ⟨_,_,len,_⟩ := length_taken valid step
  obtain ⟨rfl,rfl⟩ := quiet len
  obtain ⟨after,result⟩ := Indexed.selected_index step k valid len has
  have same := seen.deterministic (result.reads getter).1
  cases same
  exact ⟨by rw [eq];exact after,saved⟩

theorem same_index {c : Context} {w : Level} {j t}
    (valid : w.cursor.source = some c.owner) (k : w.cursor.kind = .key)
    (has : w.cursor.index < bound c)
    (first : w.heap.extra.read "nested" = some (flag false))
    (step : Indexed.Step (live c) w (j,t)) :
    t.cursor.index = w.cursor.index + 1 ∧
      t.heap.extra.read "nestedKey" = some (Indexed.number w.cursor.index) ∧
      Get getter t.heap j valueKey (.object j) 1 (.normal (Indexed.number w.cursor.index),t.heap) ∧
      ∃ u, inside c (mark w) = some (.normal (.primitive (.number c.length)),u) ∧
        t.cursor.index = u.cursor.index := by
  obtain ⟨u,size,_,ran,_⟩ := contrast valid first step
  obtain ⟨inner,saved⟩ := nested_key (w := mark w) valid k has ran
  obtain ⟨outer,result⟩ := Indexed.selected_index step k valid size has
  have same : t.heap.extra = u.heap.extra := result.2.2.2
  refine ⟨outer,?_,(result.reads getter).1,u,ran,outer.trans inner.symm⟩
  rw [same]
  exact saved

/-- Propagate an abrupt LengthOfArrayLike in the 2025 generator.
Normal return needs only data reads in this getter grammar. -/
def resume25 (c : Context) (w : Level) : Option Answer := do
  guard (inherited w c.iterator)
  let some a := w.cursor.source | do
    let (i,t) := Indexed.finish layout w
    return (.normal (.object i),t)
  let (exit,t) ← access c (body .es25 c) w a
  match exit with
  | .typeError => return (.typeError,Indexed.stopped t)
  | .throwValue v => return (.throwValue v,Indexed.stopped t)
  | .normal (.primitive (.number n)) =>
    let (i,u) ← Indexed.perform IteratorIndexed.ordinary a w.cursor.index w.cursor.kind
      (ArraySearch.toLength (ArraySearch.truncate n)) t
    return (.normal (.object i),u)
  | _ => none

theorem older {c : Context} {w : Level} {out}
    (valid : w.cursor.source = some c.owner)
    (first : w.heap.extra.read "nested" = some (flag false))
    (method : inherited w c.iterator = true)
    (step : Indexed.Step (live c) w out) :
    resume25 c w = some (.typeError,Indexed.stopped (mark w)) ∧
      (Indexed.stopped (mark w)).heap.extra.read "nested" = some (flag true) ∧
      (Indexed.stopped (mark w)).cursor.source = none := by
  obtain ⟨_,_,saved,_,_,old,_⟩ := contrast valid first step
  refine ⟨?_,saved,rfl⟩
  rw [resume25,method,valid]
  dsimp only [guard,Bind.bind,Option.bind,pure,Pure.pure]
  rw [old]
  rfl
end JsProof.Test262.IteratorReentry
