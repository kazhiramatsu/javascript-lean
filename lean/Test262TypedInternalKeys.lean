import Test262TypedInternalRead

/-!
Separate the definition of a real, observable getter from the absence
of length queries in a numeric loop. A terminal index equal to the
length is absent even if ordinary properties elsewhere have that name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInternal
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
open TypedCallbackLength (Installation Shadow parent concrete installation chain)
open TypedCallbackLength.Read (prologue namedDescriptor proto view fixedFactory)
open Properties (Applied)
open Assign (lengthKey)
open TypedArrays.Window (Method Request Span Bound)
open TypedWindow (output rebase post)

def Preserves (k : Key) (o next : Object) :=
  next.prototype = o.prototype ∧ next.own k = o.own k ∧
    next.own (key "constructor") = o.own (key "constructor")

theorem preserved {o next : Object} {fields : Properties.Fields} {k : Key}
    (step : Applied o lengthKey fields next) (different : k ≠ lengthKey) :
    Preserves k o next :=
  ⟨step.frame.1,step.frame.2.2 _ different,step.frame.2.2 _ (by decide)⟩

structure Installed (e : Element) (method : Key) : Prop where
  common : ∃ updated, Applied parent lengthKey (Shadow.counted.fields 2) updated ∧
    Preserves method parent updated
  ownProto : ∃ updated, Applied (concrete e) lengthKey (Shadow.counted.fields 1) updated ∧
    Preserves method (concrete e) updated
  localGetter : Installation e .counted false
  stable : Preserves method (TypedCallbackLength.ownBase e)
    (TypedCallbackLength.installed e .counted false)

theorem installed (e : Element) {method : Key} (diff : method ≠ lengthKey) :
    Installed e method := by
  obtain ⟨step,updated,shared⟩ := chain e .counted
  have own := installation e .counted false
  exact ⟨⟨updated,shared,preserved shared diff⟩,⟨_,step,preserved step diff⟩,own,
    preserved own.applied diff⟩

theorem different (a : Action) : key a.name ≠ lengthKey := by
  cases a <;> rw [Action.name] <;> decide

def Outside (a : Snapshot) (i : Nat) :=
  ∀ (S : Type) (h : Heap S), TypedArrayIndex.Own a h (Assign.indexKey i) none

theorem outside {a : Snapshot} {i n : Nat} (size : a.record.length = some n)
    (limit : n ≤ i) (small : i < 10) : Outside a i := by
  intro S h
  have off : a.descriptor (.ofNat i) = none := by
    refine TypedArrayIndex.absent_iff.mpr (fun j ok => ?_)
    obtain ⟨k,eq,hit⟩ := ok.bound
    have same := Option.some.inj (eq.symm.trans size)
    subst k
    have proof := of_decide_eq_true (TypedSearch.checked i small)
    have exactI : ByteConversions.integer (.number (.ofNat i)) = some (.ofNat i) := proof.2.1
    have found := Option.some.inj (exactI.symm.trans (ByteConversions.integer_iff.mpr ok.exact))
    cases found
    exact Nat.not_lt.mpr limit hit
  rw [← off]
  exact .numeric (TypedSearch.key_proof small).canonical

def count (start : Nat) : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => count (start+1) k (if Assign.indexKey start = lengthKey then n+1 else n)

theorem untouched {start work : Nat} (bound : start + work ≤ Arrays.maxLength) (n : Nat) :
    count start work n = n := by
  induction work generalizing start with
  | zero => rfl
  | succ k ih =>
    have inside : start < Arrays.maxLength := Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.succ_pos _)) bound
    have ordinal := Arrays.indexKey_parses inside
    have diff : Assign.indexKey start ≠ lengthKey := by
      intro eq
      rw [eq] at ordinal
      cases ordinal
    rw [count,ite_eq_right diff]
    apply ih
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact bound

theorem typedReads {S : Type} {ops : ArrayJoin.Ops S} {p : Plan} {h : Heap S}
    {start work : Nat} {acc : Text} {out : Outcome S Text} (n : Nat)
    (trace : Visits ops p h start acc out work) (limit : p.length ≤ Arrays.maxLength)
    (inside : start ≤ p.length) : count start work n = n := by
  apply untouched
  exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left trace.bound _)
    (Nat.le_of_eq (Nat.add_sub_of_le inside))) limit
end JsProof.Test262.TypedInternal
