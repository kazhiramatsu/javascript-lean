import Test262TypedImmutableSetFirstStep

/-!
The second semantics agrees on both writes for each earlier row.
At the failing row only the own-property probe and the Reflect.set
call are evaluated. A failed assert.sameValue terminates before the
assignment, any post-write probes, or the next constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSetFirst
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayIndex (Classified Snapshot Valid)
open TypedArrayWrite (fromView fromHeap)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open Assign (indexKey)

open TypedImmutableSet
open TypedArrayWrite (Primitive Reaches State Layout position)
open TypedImmutableGate (full Prepared column Converted)

deriving instance DecidableEq for Input
deriving instance DecidableEq for Argument
deriving instance DecidableEq for Row

def atFailure : Nat → List Row → Bool
  | 0,[] => false
  | 0,r::_ => decide (r = outOfBounds)
  | n+1,r::rs => r.input.code.hit.isSome && atFailure n rs
  | _+1,[] => false

def prior (n : Nat) (log : Column) (rows : List Row) :=
  events true log (rows.take n)

inductive Stops (locked : Protection) (a : Snapshot) (strict chain : Bool) :
    Column → List Row → Nat → Column → Prop where
  | mismatch :
      Probe locked a log outOfBounds.input false false →
      Refused locked a log outOfBounds false chain →
      Answer locked a log outOfBounds false chain true →
      Stops locked a strict chain log (outOfBounds::rest) 0 log
  | earlier :
      Tried locked a true strict chain log r →
      Answer locked a log r false chain false →
      Answer locked a (r.before true log) r chain chain false →
      Stops locked a strict chain (r.next true log) rs n final →
      Stops locked a strict chain log (r::rs) (n+1) final

variable {a : Snapshot} {locked : Protection} {strict chain : Bool}
  {log final : Column} {rs : List Row} {n : Nat}

theorem stops (t : Target locked a) (all : rs.all (fun r => r.input.accept) = true)
    (atIndex : atFailure n rs = true) (log : Column) (strict chain : Bool) :
    Stops locked a strict chain log rs n (prior n log rs) := by
  induction n generalizing rs log with
  | zero =>
    cases rs with
    | nil => cases atIndex
    | cons r rs =>
      have eq : r = outOfBounds := of_decide_eq_true atIndex
      subst r
      exact .mismatch (probe_view t (q:=outOfBounds.input) rfl _)
        (refused t (r:=outOfBounds) rfl _ _ _) (answer t (r:=outOfBounds) rfl _ _ _)
  | succ n ih =>
    cases rs with
    | nil => cases atIndex
    | cons r rs =>
      rw [List.all_cons,Bool.and_eq_true] at all
      rw [atFailure,Bool.and_eq_true] at atIndex
      have yes : r.input.code.hit.isNone = false := by
        cases found : r.input.code.hit with
        | none => rw [found] at atIndex; cases atIndex.1
        | some => rfl
      have first := answer t (r:=r) all.1 log false chain
      have second := answer t (r:=r) all.1 (r.before true log) chain chain
      rw [yes] at first second
      exact .earlier ⟨probe_view t all.1 log,fun _ => refused t all.1 log false chain,
        refused t all.1 _ chain chain,by cases strict <;> rfl,
        probe_view t all.1 _,fun _ => probe_child _ _ all.1 _⟩ first second
        (ih all.2 atIndex.2 _)

theorem Stops.unique (one : Stops locked a strict chain log rs n final)
    (two : Stops locked a strict chain log rs m last) : n = m ∧ final = last := by
  induction one generalizing m last with
  | mismatch _ _ actual =>
    cases two with
    | mismatch => exact ⟨rfl,rfl⟩
    | earlier _ other _ _ =>
      have bad := (actual.2 (fun _ _ => none) calls).symm.trans (other.2 _ calls)
      cases bad
  | earlier _ actual _ _ ih =>
    cases two with
    | mismatch _ _ other =>
      have bad := (actual.2 (fun _ _ => none) calls).symm.trans (other.2 _ calls)
      cases bad
    | earlier _ _ _ tail =>
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩
end JsProof.Test262.TypedImmutableSetFirst
