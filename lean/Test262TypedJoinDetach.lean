import Test262TypedJoinDetachChange

/-!
Detachment during ToString preserves the original loop count while
each numeric Get observes the detached witness and returns undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedArraySetup (Detached)
open TypedJoin (ReadFrom fold)
open TypedRange (Lookup)

def verify (p : Program) :=
  p.input.sample.check && decide (p.input.cells.length ≤ 10) &&
  Strings.allowed p.separator &&
  decide (fold p.separator 0 [] (List.replicate p.input.cells.length .undef) = some p.expected)

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  method : Lookup "join" TypedJoin.method (p.input.sample.request.layout e f)
    (p.input.sample.record e f).capacity
  host : Detached (p.input.sample.request.layout e f) (p.input.sample.request.capacity e)
  run : ∀ le, ∃ mem, TypedArrayIndex.Prepared p.input.sample e f le mem ∧
    let w := p.input.sample.record e f
    let post := Snapshot.mk {w with capacity:=.detached} le mem
    Indexed post.record le mem (List.replicate p.input.cells.length .undef) ∧
    Executed w post p.separator p.expected

def Passed (p : Program) := TypedRange.Roster p.input.family (Visit p)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨stages,output⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,valid⟩ := Bool.and_eq_true_iff.mp stages
  obtain ⟨sample,small⟩ := Bool.and_eq_true_iff.mp first
  refine TypedRange.roster (fun flags half e kind f maker =>
    ⟨TypedJoin.lookup _ _,TypedArraySetup.detach _ _,fun le => ?_⟩)
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (flags:=flags) (half:=half)
    (f:=f) (k:=e) sample kind maker le
  let w := p.input.sample.record e f
  let post := Snapshot.mk {w with capacity:=.detached} le mem
  have read := missing (a:=post) rfl (of_decide_eq_true small)
  refine ⟨mem,ready,read,executed (after:=post) rfl rfl ?_ valid read (of_decide_eq_true output)⟩
  rw [List.length_replicate];exact ready.length

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedJoinDetach
