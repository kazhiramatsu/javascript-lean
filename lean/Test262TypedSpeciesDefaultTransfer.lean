import Test262TypedSpeciesDefaultCreate
import Test262TypedArrayWriteState

/-!
Quantify over the element codecs selected by the constructor family.
An input to the byte writer has already passed ToNumber or ToBigInt.
Encoding still performs integer, Float16, Float32 or Float64 conversion.
Only successful writes are needed where no element value is asserted.
A same-kind full slice instead copies bytes and preserves NaN payloads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)

open DataViews (Bytes Stores zeros)
open TypedArrayIndex (region converted)
open TypedArrayResize (format)

def encodes (k : Element) (x : Datum) : Bool :=
  ((format k).encode (converted k x)).isSome

def transferable (f : Family) (xs : Column) :=
  (f.elements true).all fun k => xs.all (encodes k)

inductive Writes (w : Witness) (le : Bool) : Nat → Column → Bytes → Bytes → Prop where
  | nil : Writes w le i [] h h
  | cons : (format w.view.element).encode (converted w.view.element x) = some (bits,nan) →
      Stores (region w le i) bits h k →
      Writes w le (i+1) xs k t → Writes w le i (x::xs) h t

theorem writes {w : Witness} {xs : Column} (ok : xs.all (encodes w.view.element) = true)
    (le : Bool) (i : Nat) (h : Bytes) : ∃ t, Writes w le i xs h t := by
  induction xs generalizing i h with
  | nil => exact ⟨h,.nil⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases hit : (format w.view.element).encode (converted w.view.element x) with
    | none => rw [encodes,hit] at head;cases head
    | some pair =>
      obtain ⟨bits,nan⟩ := pair
      obtain ⟨last,rest⟩ := ih tail (i+1) ((region w le i).write bits h)
      exact ⟨last,.cons hit ((region w le i).stores bits h) rest⟩

def clone (mem : Bytes) (size : Nat) : Bytes :=
  fun b i => if b = outputBuffer ∧ i < size then mem TypedArrayStates.bufferId i else mem b i

theorem copied (mem : Bytes) (size : Nat) :
    (∀ i, i < size → clone mem size outputBuffer i = mem TypedArrayStates.bufferId i) ∧
    ∀ i, clone mem size TypedArrayStates.bufferId i = mem TypedArrayStates.bufferId i := by
  constructor
  · intro i hit;rw [clone,ite_eq_left ⟨rfl,hit⟩]
  intro i
  have different : TypedArrayStates.bufferId ≠ outputBuffer := by decide
  rw [clone,ite_eq_right (fun eq => different eq.1)]

theorem uniform {a : Input} {body : TypedSpecies.Claim} {direct : Bool} (good : a.valid = true)
    (build : ∀ k f le mem, k ∈ a.family.elements true → Prepared a.sample k f le mem →
      body k f le mem) : Complete a body direct := by
  intro flags mode half le
  generalize folded : (if direct then flags.direct else flags.factories) = fs
  have covered : ∀ f ∈ fs, f ∈ a.sample.options flags := by
    intro f member
    rw [← folded] at member
    exact TypedSpecies.selected a flags direct mode member
  clear folded
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun x h => covered x (.tail f h))
    intro k contains
    obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (Bool.and_eq_true_iff.mp good).1
      contains (covered f (.head _)) le
    have yes := ((a.family.admitted k half).mp contains).1
    exact ⟨mem,ready,build _ _ _ _ ((a.family.admitted k true).mpr ⟨yes,.inl rfl⟩) ready⟩

def emit (family : Family) (h : TypedCallback.Memory) (i : Nat) (v : V) :
    Option (Outcome TypedCallback.Log Unit) := do
  let .primitive d := v | none
  guard (decide (i = h.extra.writes.length))
  let .normal x ← TypedArrayWrite.scalar (decide (family = .big)) d | none
  return (.normal (),{h with extra:={h.extra with writes:=x::h.extra.writes}})

def mapper (a : Input) (d : Datum) : TypedCallback.Machine :=
  let q := TypedCallback.machine a.base false (TypedSpecies.constant .map d)
  {q with hooks:={q.hooks with emit:=emit a.family}}

def mapped (a : Input) (d : Datum) : Option Column := do
  let out ← (mapper a d).run TypedCallback.initial
  guard (decide (out.result = .normal (.object TypedCallback.sinkId) ∧
    out.heap.extra.writes.reverse.length = a.cells.length))
  return out.heap.extra.writes.reverse

def Mapped (a : Input) (d : Datum) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (xs : Column) :=
  let q := mapper a d
  ∃ out, TypedArrays.Callback.Traversal q TypedCallback.initial q.loop.begin 0 out ∧
    out.result = .normal (.object TypedCallback.sinkId) ∧
    out.heap.extra.writes.reverse = xs ∧ xs.length = a.cells.length ∧
    (∀ event ∈ out.events, event.index < a.cells.length ∧
      event.slot = .normal (some ((a.sample.snapshot k f le mem).value event.index)))

theorem mapping {a : Input} {d : Datum} {k : Element} {f : Factory} {le : Bool}
    {mem : Bytes} {xs : Column} (valid : a.valid = true) (built : Prepared a.sample k f le mem)
    (ran : mapped a d = some xs) : Mapped a d k f le mem xs := by
  obtain ⟨out,run,rest⟩ := unpack ran
  obtain ⟨_,eq,done⟩ := unpack rest
  obtain ⟨same,length⟩ := of_decide_eq_true (guarded eq)
  cases done
  have visit := (TypedArrays.Callback.checked (q:=mapper a d) (TypedSpecies.small valid) run).1
  refine ⟨out,visit,same,rfl,length,?_⟩
  intro event seen
  obtain ⟨h,pos,s,x,inside,got,rfl⟩ := TypedArrays.Callback.visited visit seen
  have ok := TypedArrays.Callback.in_bounds inside
  have read := TypedCallback.readback (p:=a.base) (strict:=false)
    (c:=TypedSpecies.constant .map d) (h:=h) built _ ok
  cases got.symm.trans read
  exact ⟨ok,rfl⟩

end JsProof.Test262.TypedSpeciesDefault
