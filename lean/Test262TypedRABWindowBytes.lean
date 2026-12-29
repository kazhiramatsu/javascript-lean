import Test262TypedRABWindowConstruct
import ObjectTypedWindowRefresh

/-!
Results are scoped snapshots. Native slice allocates fixed storage
with no [[ArrayBufferMaxByteLength]] slot. A subarray reads the live
resizable block instead. Operations on the source never mutate a copy.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Window (Method Span)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected normalize emitted cells)
open IteratorStable (Module Action Part Grammar)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat name throwing)
open TypedSpeciesDefault (fresh)

open TypedArrays.Window (Refreshed Copied clone aliased)
open TypedArrays.Transfer (lane)

structure Output where
  witness : Witness
  maximum : Option Nat
  data : Bytes

def Output.resizable (o : Output) := o.maximum.isSome

def Output.get (o : Output) (le : Bool) (i : Nat) : V :=
  (format o.witness.view.element).decode ((lane o.witness.view le i).read o.data)

def output (r : Region) (a : Span) (e : Element) (b : Block) : Method → Output
  | .slice =>
    let dst := fresh e a.count
    ⟨dst,none,clone (r.record e b) dst a b.data⟩
  | .subarray => ⟨target (sub r a) e b,some b.maximum,b.data⟩

variable {s : Buffer} {r t : Region} {e : Element} {le : Bool} {b : Block}
  {a : Span} {m : Method} {i : Nat} {xs : List Datum} {q : Query}

theorem copied (r : Region) (a : Span) (e : Element) (b : Block) :
    Copied (r.record e b) (fresh e a.count) a b.data (output r a e b .slice).data :=
  ⟨(by decide : 0 ≠ TypedSpecies.outputBuffer),rfl,rfl⟩

def Refetch (r : Region) (a : Span) (e : Element) (b : Block) : Prop :=
  let dst := fresh e a.count
  let src := r.record e b
  Refreshed (fun _ => .live b.size) src a dst
    (.normal (if a.count = 0 then .empty dst else .copy dst src a.first a.count))

theorem refetched (image : Image e le s b) (size : (r.length s.size).isSome = true) :
    Refetch r (cut q r s) e b := by
  let a := cut q r s
  have len : (r.record e b).length = some a.finish := by
    rw [IteratorResize.measured image]
    change r.length s.size = some ((r.length s.size).getD 0)
    cases ok : r.length s.size with
    | none => rw [ok] at size;cases size
    | some => rfl
  dsimp only [Refetch]
  by_cases empty : (cut q r s).count = 0
  · rw [ite_eq_left empty];exact .skip empty
  · rw [ite_eq_right empty]
    have done := Refreshed.bytes (read:=fun _ => .live b.size) (src:=r.record e b)
      (span:=a) (result:=fresh e a.count) (Nat.pos_of_ne_zero empty) len
    rw [Nat.min_self] at done
    exact done

theorem projected_cell (r : Region) (e : Element) (le : Bool) (b : Block) (i : Nat) :
    (format e).decode ((lane (r.view e) le i).read b.data) =
      ForOf.Resize.load e le (r.offset+i) b := by
  unfold ForOf.Resize.load ForOf.Resize.array TypedArrays.Fixed.span lane Region.view
  dsimp only
  rw [Nat.add_mul]

theorem shifted (r : Region) (a : Span) (e : Element) (le : Bool) (b : Block)
    (m : Method) (hit : i < a.count) :
    (output r a e b m).get le i = ForOf.Resize.load e le (r.offset+(a.first+i)) b := by
  rw [← projected_cell]
  cases m with
  | slice => exact congrArg (format e).decode ((copied r a e b).bits hit le)
  | subarray =>
    have hit := aliased a (r.record e b) TypedSpecies.resultId le i b.data
    rw [aliases] at hit
    exact congrArg (format e).decode hit

inductive Compared (o : Output) (le : Bool) : Nat → List Datum → Prop where
  | done : Compared o le j []
  | next : j < o.witness.length.getD 0 → normalize (o.get le j) = some d →
      Compared o le (j+1) ds → Compared o le j (d::ds)

def Equal (o : Output) (le : Bool) (xs : List Datum) :=
  o.witness.length = some xs.length ∧ Compared o le 0 xs

theorem compared (image : Image e le s b)
    (len : (output r a e b m).witness.length = some a.count)
    (room : i+xs.length = a.count)
    (ok : equal s (format e).big (r.offset+(a.first+i)) xs = true) :
    Compared (output r a e b m) le i xs := by
  induction xs generalizing i with
  | nil => exact .done
  | cons d ds ih =>
    obtain ⟨pair,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨inside,value⟩ := Bool.and_eq_true_iff.mp pair
    have pos : i < a.count := by
      rw [← room,List.length_cons]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    refine .next ?_ ?_ (ih ?_ ?_)
    · rw [len];exact pos
    · rw [shifted r a e le b m pos,image.atIndex _ (of_decide_eq_true inside)]
      exact of_decide_eq_true value
    · rw [List.length_cons,Nat.add_comm ds.length,← Nat.add_assoc] at room
      exact room
    · rw [← Nat.add_assoc a.first,← Nat.add_assoc r.offset (a.first+i)]
      exact tail

theorem equal_values (image : Image e le s b)
    (ok : q.check r s (format e).big = true) :
    Equal (output r (cut q r s) e b q.method) le q.want := by
  obtain ⟨pair,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ready,size⟩ := Bool.and_eq_true_iff.mp pair
  have same := of_decide_eq_true size
  let a := cut q r s
  have len : (output r a e b q.method).witness.length = some a.count := by
    cases kind : q.method with
    | slice => exact TypedSpeciesDefault.fresh_length _ _
    | subarray =>
      rw [kind] at ready
      exact (IteratorResize.measured image).trans (of_decide_eq_true ready)
  exact ⟨len.trans (congrArg some same),
    compared image len ((Nat.zero_add _).trans same.symm) all⟩
end JsProof.Test262.TypedRABWindow
