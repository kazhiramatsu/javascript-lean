import Test262SmTypedWalkMethod
import Test262SmTypedSearchWrite

/-!
Model the omitted count on the fixed buffer, both successful numeric Set operations and the transfer of the same backing store. The assignment proof quantifies over the caller heap and both byte orders.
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

def allocation (e : Element) (n : Nat) : TypedArrays.Region.Input Unit :=
  ⟨e,bufferId,true,fun s => (.ok 0,s),none,fun _ => live e n⟩

structure Allocated (e : Element) (n : Nat) : Prop where
  amount : SmTypedAcross.Width e n false
  size : DataViews.toIndex (.ofNat (n*e.bytes)) = .ok (n*e.bytes)
  fixed : TypedArrays.Region.Constructed (allocation e n) targetId () (.ok (view e n),())
  length : (view e n).length = some n
  backing : (view e n).view.buffer = bufferId
  post : TypedArraySetup.Detached (config e n) (bytesOf e n)
  detached : (Buffers.Slots.array (bytesOf e n) none).detach = some (.detached none)

theorem allocated (small : n ≤ 4096) (ok : Fits e n) : Allocated e n := by
  refine ⟨SmTypedAcross.width ok false,(SmTypedAcross.bound e small).2,?_,
    (SmTypedSet.built _ small).available,rfl,TypedArraySetup.detach ..,rfl⟩
  have region := TypedArrays.Region.Extent.implicit (e:=e) (start:=0)
    (size:=n*e.bytes) (fixed:=true) rfl (Nat.mul_mod_left ..) (Nat.zero_le _)
  rw [Nat.sub_zero,Nat.mul_div_cancel _ e.positive] at region
  exact .aligned (start:=0) rfl (Nat.zero_mod _) (.omitted rfl (.success rfl region))

def place (e : Element) (n : Nat) (le : Bool) : TypedArrayWrite.Layout :=
  ⟨targetId,(config e n).view,le⟩

def memory (e : Element) (n : Nat) (h : Store) (b : Bytes) : TypedArrayWrite.State Unit :=
  ⟨live e n,b,h⟩

def Assigned (e : Element) (n : Nat) (le : Bool) (i : Nat) (d : Datum) (b t : Bytes) : Prop :=
  ∀ (h : Store) (hook : TypedArrayWrite.Primitive Unit) (call : Calls Unit),
    TypedArrayWrite.setIndexed hook call (place e n le) (memory e n h b)
      (Assign.indexKey i) (.primitive d) target = some (.normal true,memory e n h t)

structure Wrote (e : Element) (n : Nat) (le : Bool) (i : Nat) (d : Datum) (b t : Bytes) : Prop where
  assigned : Assigned e n le i d b t
  fill : ∀ {xs u}, TypedArrayIndex.Filled (view e n) le (i+1) xs t u →
    TypedArrayIndex.Filled (view e n) le i (d::xs) b u

theorem wrote (a : Allocated e n) (position : i < n) (keyBound : i < 10)
    (converted : TypedArrayWrite.scalar (TypedArrayWrite.isBig e) d = some (.normal d))
    (exactValue : TypedArrayIndex.exactCell e d = true) (le : Bool) (b : Bytes) :
    ∃ t, Wrote e n le i d b t := by
  have keyOK := TypedSearch.key_proof keyBound
  have valid := keyOK.valid _ _ a.length position
  obtain ⟨word,nan,encoded,decoded⟩ := ByteConversions.compare_iff.mp exactValue
  let span := TypedArrayIndex.region (view e n) le i
  refine ⟨span.write word b,?_,fun rest => .cons encoded decoded (span.stores word b) rest⟩
  intro h hook call
  have effect : TypedArrayWrite.Mutation (place e n le) (memory e n h b) (.ofNat i) d
      (memory e n h (span.write word b)) := .hit valid encoded
  exact TypedArrayWrite.indexed_iff.mpr ⟨_,keyOK.canonical,.same rfl
    (.done (.scalar rfl converted) effect)⟩

structure Initialized (e : Element) (a b : Datum) (le : Bool) (t : Bytes) : Prop where
  acquired : Allocated e 2
  writes : ∃ u, Assigned e 2 le 0 a DataViews.zeros u ∧ Assigned e 2 le 1 b u t
  stored : Holds (view e 2) le t 0 [a,b]
  elsewhere : SmTypedAcross.Frame (view e 2) DataViews.zeros t

theorem initialized (a : Allocated e 2) (fit : ValuesFit e [x,y]) (le : Bool) :
    ∃ t, Initialized e x y le t := by
  have exactValues := fit.lane.1
  rw [List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at exactValues
  obtain ⟨u,l⟩ := wrote a (show 0 < 2 by decide) (by decide) (fit.scalar x (.head _))
    exactValues.1 le DataViews.zeros
  obtain ⟨t,r⟩ := wrote a (show 1 < 2 by decide) (by decide) (fit.scalar y (.tail _ (.head _)))
    exactValues.2.1 le u
  have filled := l.fill (r.fill .nil)
  exact ⟨t,a,⟨u,l.assigned,r.assigned⟩,SmTypedClone.observed filled,
    SmTypedAcross.writes_frame filled⟩

end JsProof.Test262.SmTypedEnd
