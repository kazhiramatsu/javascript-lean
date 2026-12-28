import Test262IteratorSavedSliceRead

/-!
A saved value holds its own completed result heap. Once stored it is
never detached, resized or written. A lookup reads that same value,
without executing slice again on the current buffer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSavedSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResizeSlice (Input Equal compareValues)
open IteratorStable (Action Part)


abbrev Snapshot := Nat × Memory
abbrev Saved := Name → Option Snapshot

def Aligned (m : Expectations) (env : Saved) :=
  ∀ x xs, m x = some xs → ∃ i h, env x = some (i,h) ∧ Equal h i xs

theorem inserted {m : Expectations} {env : Saved} {x : Name} {xs i h}
    (old : Aligned m env) (ok : Equal h i xs) :
    Aligned (install m x xs) (install env x (i,h)) := by
  intro y ys known
  by_cases same : y = x
  · subst y
    rw [install,ite_eq_left rfl] at known
    cases known
    exact ⟨i,h,ite_eq_left rfl,ok⟩
  · rw [install,ite_eq_right same] at known ⊢
    exact old y ys known

def Query.input (q : Query) (vs : Views) (s : Buffer) : Input := ⟨vs.get q.view,s,none⟩

def Query.accept (vs : Views) (s : Buffer) (big : Bool) (q : Query) :=
  if q.use = .lookup then true
  else ((q.input vs s).copy big start []).any fun pair => compareValues pair.2 pair.1 q.want

def test (vs : Views) (s : Buffer) (q : Query) :=
  q.accept vs s false && q.accept vs s true

structure Taken (vs : Views) (e : Element) (le : Bool) (s : Buffer) (b : Block)
    (q : Query) (i : Nat) (h : Memory) : Prop where
  source : Image e le s b
  measured : ((q.input vs s).ops (format e).big).base.get start owner lengthKey =
      some (.normal (ArrayFrom.index (((vs.get q.view).record e b).length.getD 0)),start)
  reads : ∀ t k, k < Arrays.maxLength →
    ArrayEdit.probe ((q.input vs s).ops (format e).big) t owner k =
      some (.normal (concrete (vs.get q.view) e le b k),t)
  copy : (q.input vs s).Copied (format e).big start [] i h
  expected : Equal h i q.want

theorem taken {vs s e le b} {q : Query} (image : Image e le s b)
    (call : q.use ≠ .lookup) (ok : test vs s q = true) :
    ∃ i h, Taken vs e le s b q i h := by
  obtain ⟨numbers,bigint⟩ := Bool.and_eq_true_iff.mp ok
  have hit : q.accept vs s (format e).big = true := by
    cases (format e).big
    · exact numbers
    · exact bigint
  rw [Query.accept,ite_eq_right call] at hit
  cases done : (q.input vs s).copy (format e).big start [] with
  | none => rw [done] at hit;cases hit
  | some pair =>
    obtain ⟨i,h⟩ := pair
    rw [done] at hit
    refine ⟨i,h,image,IteratorResizeSlice.length (a:=q.input vs s) image start,?_,
      IteratorResizeSlice.executed done,IteratorResizeSlice.compared hit⟩
    intro t k bound
    apply IteratorResizeSlice.probe (a:=q.input vs s) (le:=le) _ bound
    rw [Plan.atState]
    cases t.extra.resized <;> exact image

theorem deterministic {vs s e le b q i j h t}
    (left : Taken vs e le s b q i h) (right : Taken vs e le s b q j t) :
    i = j ∧ h = t := by
  obtain ⟨_,l⟩ := left.copy.2
  obtain ⟨_,r⟩ := right.copy.2
  have same := l.deterministic r
  cases same
  exact ⟨rfl,rfl⟩
end JsProof.Test262.IteratorSavedSlice
