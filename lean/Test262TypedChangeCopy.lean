import Test262TypedChangeSyntax

/-!
The sort collects the source before writing. Reverse traverses descending
source indices interleaved with ascending stores. With skips the replaced
source index. All three allocate through the same-type intrinsic.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

inductive Gathered (a : Snapshot) : Nat → Column → Prop where
  | done : Gathered a i []
  | next : fetches a i x → Gathered a (i+1) xs → Gathered a i (x::xs)

inductive Reversed (a : Snapshot) (dst : Witness) :
    Nat → Nat → Column → History → History → Prop where
  | done : Reversed a dst i 0 [] h h
  | next : fetches a n x → Writes dst a.little i [x] [y] h t →
      Reversed a dst (i+1) n ys t out → Reversed a dst i (n+1) (y::ys) h out

def Method (r : Row) (a : Snapshot) (log : History) :=
  let xs := r.origin.cells
  let dst := fresh a.record.view.element xs.length
  match r.op with
  | .reverse => Reversed a dst 0 xs.length r.expected [] log
  | .sort desc => Gathered a 0 xs ∧ InOrder (actionKey desc) xs r.expected ∧ Difference desc
  | .replace i x => ∃ k v, Checked (TypedWith.machine .plain (some xs.length))
      TypedWith.start (.primitive i) (.primitive x) (.normal (.copy xs.length k v),TypedWith.start) ∧
      TypedWith.Loop a dst a.little k v 0 xs.length r.expected [] log

structure Answer (r : Row) (a : Snapshot) : Prop where
  different : Independent a.record r.origin.cells.length
  complete : ∃ log, Stored a.record.view.element r.origin.cells.length a.little
    r.expected r.expected log ∧ Method r a log

variable {a : Snapshot} {xs ys : Column} {i n : Nat} {r : Row}
  {dst : Witness} {prior log : History}

theorem gather (all : ∀ j x, atIndex xs j = some x → fetches a (i+j) x) :
    Gathered a i xs := by
  induction xs generalizing i with
  | nil => exact .done
  | cons x xs ih =>
    refine .next (all 0 x rfl) (ih ?_)
    intro j v hit
    have read := all (j+1) v hit
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact read

theorem reads (source : Image a xs) : Gathered a 0 xs := by
  apply gather
  intro j x hit
  rw [Nat.zero_add]
  exact source.cells j x hit

theorem backwards (source : Image a xs) (bound : n ≤ 10)
    (write : Writes dst a.little i (reverseCells xs n) ys prior log) :
    Reversed a dst i n ys prior log := by
  induction n generalizing i ys prior with
  | zero =>
    rw [reverseCells] at write
    cases write
    exact .done
  | succ n ih =>
    rw [reverseCells] at write
    cases write with
    | cons scalar enc dec rest =>
      exact .next (source.read bound) (.cons scalar enc dec .nil) (ih (Nat.le_of_succ_le bound) rest)

theorem reverse_length (xs : Column) (n : Nat) : (reverseCells xs n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [reverseCells,List.length_cons,ih]

theorem answered (source : Image a r.origin.cells) (small : r.origin.cells.length ≤ 10)
    (free : Independent a.record r.origin.cells.length)
    (run : apply r.origin.cells r.op = some r.expected)
    (exact : normalize a.record.view.element r.expected = some r.expected) : Answer r a := by
  refine ⟨free,?_⟩
  unfold Method
  cases eq : r.op with
  | reverse =>
    rw [eq,apply] at run
    have identity := Option.some.inj run
    have full := (congrArg List.length identity.symm).trans (reverse_length _ _)
    obtain ⟨log,store⟩ := TypedSameType.completed small full exact a.little
    refine ⟨log,store,backwards source small ?_⟩
    rw [identity];exact store.writes
  | sort desc =>
    rw [eq,apply] at run
    have order := TypedArrays.Order.order_iff.mp run
    obtain ⟨log,store⟩ := TypedSameType.completed small order.length exact a.little
    exact ⟨log,store,reads source,order,difference desc⟩
  | replace i x =>
    rw [eq,apply] at run
    obtain ⟨⟨out,last⟩,call,rest⟩ := Assign.bind_some_iff.mp run
    cases out with
    | typeError | throwValue _ => cases rest
    | normal step =>
      cases step with
      | range => cases rest
      | copy n k v =>
        dsimp only [guard] at rest
        split at rest
        · rename_i ok
          obtain ⟨hn,hh⟩ := ok
          subst n last
          have same : TypedWith.input r.origin.cells k v 0 r.origin.cells.length = r.expected :=
            Option.some.inj rest
          have length := (congrArg List.length same.symm).trans (TypedWith.input_length _ _ _ _ _)
          obtain ⟨log,store⟩ := TypedSameType.completed small length exact a.little
          have bound : 0 + r.origin.cells.length ≤ 10 := by rw [Nat.zero_add];exact small
          refine ⟨log,store,k,v,TypedArrays.Replacement.checked_iff.mp call,
            TypedWith.loop source bound ?_⟩
          rw [same];exact store.writes
        · cases rest
end JsProof.Test262.TypedChange
