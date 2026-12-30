import ObjectLiteralMatrixLoop

/-! Soundness for arbitrary finite groups of admitted literal tests.
The proof factors across rows and queries, so kernel replay checks each
input and each function once. It never relies on host-side test output. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralMatrix
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCallback (Body Fits)
open LiteralCursor (heap)
open Enumerate (Fields Rows Visible namesOf item create created)

inductive Sequence (rs : List Row) : Heap Unit → List Loop → Heap Unit → Prop where
  | nil : Sequence rs h [] h
  | cons : Completed rs group h u → Sequence rs u rest t → Sequence rs h (group::rest) t

structure Program where
  rows : List Row
  groups : List Loop
  deriving Repr, Lean.ToExpr, DecidableEq

def Program.valid (p : Program) := registered p.rows && p.groups.all Loop.valid

structure Satisfied (p : Program) : Prop where
  registered : Registered p.rows
  sequence : ∃ t, Sequence p.rows (world (beginTable p.rows)) p.groups t

variable {rs : List Row} {xs : List Object} {groups : List Loop} {p : Program}

theorem sequence (ready : Registered rs) (valid : groups.all Loop.valid = true)
    (here : Present rs (world xs)) :
    ∃ t, Sequence rs (world xs) groups t := by
  induction groups generalizing xs with
  | nil => exact ⟨_,.nil⟩
  | cons g more ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨ys,done⟩ := complete ready yes here
    obtain ⟨t,later⟩ := ih rest done.table
    exact ⟨t,.cons done later⟩

theorem satisfied (ok : p.valid = true) : Satisfied p := by
  obtain ⟨rows,groups⟩ := Bool.and_eq_true_iff.mp ok
  have reg := registration rows
  exact ⟨reg,sequence reg groups (initial p.rows)⟩

variable {h t : Heap Unit} {id : ObjectId} {r : Row} {miss : Bool}
  {queries : List Query} {target : Query} {g : Loop} {items : List Value}

theorem Iterated.observed (done : Iterated id r miss h queries t) (member : target ∈ queries) :
    ∃ before after, Compared id r miss target before after := by
  induction done with
  | nil => cases member
  | next step _ ih =>
    cases member with
    | head => exact ⟨_,_,step⟩
    | tail _ ok => exact ih ok

theorem Traversed.observed (done : Traversed g h id rs items t)
    (row : r ∈ rs) (member : target ∈ g.inputs) :
    ∃ fn before after, Compared fn r g.miss target before after := by
  induction done with
  | nil => cases row
  | cons _ run _ ih =>
    cases row with
    | head => exact ⟨_,run.observed member⟩
    | tail _ yes => exact ih yes

theorem Sequence.observed (done : Sequence rs h groups t) (group : g ∈ groups)
    (row : r ∈ rs) (member : target ∈ g.inputs) :
    ∃ fn before after, Compared fn r g.miss target before after := by
  induction done with
  | nil => cases group
  | cons complete _ ih =>
    cases group with
    | head =>
      obtain ⟨_,_,_,_,_,_,run⟩ := complete.effects
      exact run.observed row member
    | tail _ yes => exact ih yes

theorem Satisfied.every (done : Satisfied p) (group : g ∈ p.groups)
    (row : r ∈ p.rows) (member : target ∈ g.inputs) :
    ∃ fn before after, Compared fn r g.miss target before after := by
  obtain ⟨_,seq⟩ := done.sequence
  exact seq.observed group row member

end JsProof.Objects.LiteralMatrix
