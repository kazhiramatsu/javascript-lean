import Test262SmTypedEndMemory

/-!
For any admissible sequence and prefix, expose the exact boundary between a yielded value and the call observing completion. Detachment destroys access to the backing cells. An exhausted iterator remains closed, and an open one throws before reading any replacement cell. No retry after an abrupt result is modeled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEnd
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedIterCore (projected bytes access Next start)
open IteratorIndexed (initial layout)
open SmTypedSeries (view)
open SmTypedClone (ValuesFit)
open SmTypedSet (bytesOf)

open Indexed (World viewNext Cells finish)
open TypedArrays.Iter (Delivered Extends Matches)
open SmTypedWalk (Inspected)
variable {S : Type}

/-- Calls ending immediately after a yielded item keep the source active.
No extra probe for 'done' is inserted, even after the last value. -/
inductive Open (lookup : Heap S → Prop) (p : Indexed.Layout) (wt : Witness) (cells : Cells) :
    World S → List Row → World S → Prop where
  | stop : lookup u.heap → u.cursor.source = some wt.id → Open lookup p wt cells u [] u
  | read : lookup w.heap → viewNext p wt cells w = some (.normal out) →
      Delivered p w.heap row out → Inspected p out (some row) →
      out.2.cursor = (Indexed.advance w w.cursor.index).cursor →
      Open lookup p wt cells out.2 xs t → Open lookup p wt cells w (row::xs) t

variable {p : Indexed.Layout} {wt : Witness} {cells : Cells} {u w : World S}
  {lookup : Heap S → Prop}

theorem Open.after (run : Open lookup p wt cells w xs u) :
    Extends w.heap u.heap ∧ lookup u.heap ∧ u.cursor.source = some wt.id ∧
    u.cursor.index = w.cursor.index + xs.length := by
  induction run with
  | stop get src => exact ⟨fun _ _ h => h,get,src,rfl⟩
  | @read w out row xs t _ _ delivered _ cursor _ ih =>
    refine ⟨fun i v h => ih.1 i v (delivered.preserved i v h),ih.2.1,ih.2.2.1,?_⟩
    rw [ih.2.2.2,cursor]
    change w.cursor.index+1+xs.length = w.cursor.index + (row::xs).length
    rw [Nat.add_assoc,Nat.add_comm 1,List.length_cons]

theorem stop_after (read rest : Column)
    (accesses : ∀ t, Extends w.heap t → lookup t) (live : w.cursor.source = some wt.id)
    (size : wt.length = some (w.cursor.index + (read ++ rest).length))
    (bound : w.cursor.index + (read ++ rest).length ≤ ArraySearch.limit)
    (source : Matches cells w.cursor.index (read ++ rest)) :
    ∃ t, Open lookup p wt cells w (rows w.cursor.kind w.cursor.index read) t := by
  induction read generalizing w with
  | nil => exact ⟨w,.stop (accesses _ (fun _ _ h => h)) live⟩
  | cons x xs ih =>
    obtain ⟨hit,tail⟩ := source
    rw [List.cons_append,List.length_cons,Nat.add_comm (xs ++ rest).length 1,
      ← Nat.add_assoc] at size bound
    obtain ⟨out,call,result,cursor⟩ := TypedArrays.Iter.one (p:=p) live size bound
      (Nat.le_add_right _ _) hit
    have src : out.2.cursor.source = some wt.id := by rw [cursor]; exact live
    have len : out.2.cursor.index = w.cursor.index + 1 := by rw [cursor]; rfl
    have kind : out.2.cursor.kind = w.cursor.kind := by rw [cursor]; rfl
    rw [← len] at size bound tail
    obtain ⟨u,run⟩ := ih (fun t keep =>
      accesses t (fun j o h => keep j o (result.preserved j o h))) src size bound tail
    rw [len,kind] at run
    exact ⟨u,.read (accesses _ (fun _ _ h => h)) call result (SmTypedWalk.inspected result)
      cursor run⟩

def detached (wt : Witness) : Witness := {wt with capacity := .detached}

theorem open_error_iff :
    viewNext p (detached wt) cells u = some .typeError ↔ u.cursor.source = some wt.id :=
  ⟨fun h => (Indexed.view_error.mp h).1,fun h => Indexed.view_after_detach h _ _⟩

theorem Open.interrupted (run : Open lookup p wt cells w xs u) (after : Cells) :
    viewNext p (detached wt) after u = some .typeError :=
  open_error_iff.mpr run.after.2.2.1

theorem at_length (run : Open lookup p wt cells w (rows w.cursor.kind w.cursor.index xs) u)
    (size : wt.length = some (w.cursor.index + xs.length)) :
    wt.length = some u.cursor.index ∧ ∀ after, viewNext p (detached wt) after u = some .typeError := by
  have count (k i) : (rows k i xs).length = xs.length := by
    clear run size
    induction xs generalizing i with
    | nil => rfl
    | cons _ _ ih => rw [rows,List.length_cons,ih,List.length_cons]
  rw [run.after.2.2.2,count]
  exact ⟨size,run.interrupted⟩

theorem closed (run : Trace lookup p wt cells w xs u) (replacement : Witness) (after : Cells) :
    viewNext p replacement after u = some (.normal (finish p u)) ∧
    (finish p u).2.cursor.source = none ∧
    IteratorResult.Created u.heap p.object .undef true (finish p u).1 (finish p u).2.heap ∧
    Inspected p (finish p u) none := by
  have result := (Indexed.emitted p u .undef true).2
  exact ⟨run.stays_closed _ _,run.finished,result,_,rfl,fun _ => result.reads _⟩

theorem exclusive (a : Open lookup p wt cells w xs u) (b : Trace alt q wt data x ys u) :
    False := by
  have src := a.after.2.2.1
  rw [b.finished] at src
  cases src

end JsProof.Test262.SmTypedEnd
