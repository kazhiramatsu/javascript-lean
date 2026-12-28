import Test262IteratorReentryAccess
import ObjectIteratorControl

/-!
ECMA-262 (2025) §§23.1.5 and 27.5.3.2–3 set the generator to
executing before the getter call. The 2026 ordinary cursor accepts
the recursive request. Both start with the same flag update,
iterator lookup, method lookup and receiver.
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

inductive Edition where
  | es25 | es26

def executing (w : Level) : Helper.Memory StringScripts.State :=
  ⟨w.heap.nodes,⟨.executing,w.heap.extra⟩⟩

def busy (w : Level) : Option Answer := do
  let (exit,t) ← Helper.immediate layout.object (executing w) .next
  return (exit,⟨⟨t.nodes,t.extra.data⟩,w.cursor⟩)

theorem busy_receiver (w : Level) :
    busy w = some (.typeError,w) ∧
    Helper.immediate layout.object (executing w) .next = some (.typeError,executing w) :=
  ⟨rfl,rfl⟩

def sameReceiver (c : Context) (w : Level) : Bool :=
  decide (w.heap.extra.read "iterator" = some (.object c.iterator)) &&
  inherited w c.iterator

def inside (c : Context) (w : Level) : Option Answer := do
  let (.normal j,t) ← request (engine c (guardedBody c)) (active c w) c.iterator | none
  let v ← staticRead t.heap j valueKey
  return (.normal (.primitive (.number c.length)),write t "nestedKey" v)

def body (ed : Edition) (c : Context) : Body := fun w => do
  if w.heap.extra.read "nested" = some (flag false) then
    let t := mark w
    guard (sameReceiver c t)
    match ed with
    | .es25 => busy t
    | .es26 => inside c t
  else guardedBody c w

def live (c : Context) := engine c (body .es26 c)

theorem entered {c w n t} (first : w.heap.extra.read "nested" = some (flag false))
    (ok : body .es26 c w = some (.normal (.primitive (.number n)),t)) :
    sameReceiver c (mark w) = true ∧ inside c (mark w) = some (.normal (.primitive (.number n)),t) ∧
    body .es25 c w = some (.typeError,mark w) := by
  rw [body,ite_eq_left first] at ok
  obtain ⟨_,yes,ran⟩ := unpack ok
  refine ⟨guarded yes,ran,?_⟩
  rw [body,ite_eq_left first]
  exact repack yes (busy_receiver _).1

theorem recursion {c w n z} (ok : inside c w = some (.normal (.primitive (.number n)),z)) :
    ∃ j t v, Indexed.Step (engine c (guardedBody c)) w (j,t) ∧
      Get getter t.heap j valueKey (.object j) t.heap.nodes.length (.normal v,t.heap) ∧
      n = c.length ∧ z = write t "nestedKey" v ∧ z.heap.extra.read "nestedKey" = some v := by
  obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack ok
  cases exit with
  | normal j =>
    obtain ⟨_,got,eq⟩ := unpack rest
    cases eq
    exact ⟨_,_,_,(IteratorIndexed.requested ran).2.2,IteratorPlan.static_get got _,rfl,rfl,local_read _ _ _⟩
  | _ => cases rest

theorem length_taken {ops : Engine} {w : Level} {a out}
    (source : w.cursor.source = some a) (ok : Indexed.Step ops w out) :
    ∃ n t, ops.length w a = some (n,t) ∧ n ≤ ArraySearch.limit := by
  cases ok with
  | completed closed => cases source.symm.trans closed
  | emit hit read bound | exhausted hit read bound =>
    cases hit.symm.trans source
    exact ⟨_,_,read,bound⟩

/-- The same heap read calls the same getter in both editions.
In 2025 the nestedKey assignment and literal return are unreachable. -/
theorem contrast {c : Context} {w : Level} {out}
    (source : w.cursor.source = some c.owner)
    (first : w.heap.extra.read "nested" = some (flag false))
    (ok : Indexed.Step (live c) w out) :
    ∃ t, (live c).length w c.owner = some (ArraySearch.toLength (ArraySearch.truncate c.length),t) ∧
      (mark w).heap.extra.read "nested" = some (flag true) ∧
      inside c (mark w) = some (.normal (.primitive (.number c.length)),t) ∧
      Get (calls c (body .es26 c) w.cursor) w.heap c.owner Assign.lengthKey (.object c.owner)
        w.heap.nodes.length (.normal (.primitive (.number c.length)),t.heap) ∧
      access c (body .es25 c) w c.owner = some (.typeError,mark w) ∧
      Get (calls c (body .es25 c) w.cursor) w.heap c.owner Assign.lengthKey (.object c.owner)
        w.heap.nodes.length (.typeError,(mark w).heap) := by
  obtain ⟨_,t,measured26,_⟩ := length_taken source ok
  obtain ⟨n,ran,rfl,_⟩ := measured measured26
  obtain ⟨_,read,hit⟩ := accessed ran
  obtain ⟨_,nested,err⟩ := entered first read
  obtain ⟨_,_,_,_,_,rfl,_⟩ := recursion nested
  have old : access c (body .es25 c) w c.owner = some (.typeError,mark w) := by
    obtain ⟨_,yes,_⟩ := unpack ran
    exact repack yes err
  exact ⟨_,measured26,local_read _ _ _,nested,hit,old,(accessed old).2.2⟩
end JsProof.Test262.IteratorReentry
