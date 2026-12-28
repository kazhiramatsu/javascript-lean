import Test262TypedRABAttemptMachine

/-!
Undefined in a selected filter slot first becomes NaN. Numeric typed
arrays preserve that observation only on the float constructors. Integer
conversions and clamping store positive zero. The retained byte witness
covers either endianness and leaves the NaN payload unobserved.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open IteratorAttempt (Frame Call Attempt Answer Check Leaf Vector Assertions)
open TypedArrayFamily (Family Features)
open IteratorAttempt (tracking freshBlock Clear Physical phase indexArg)
open IteratorResizeCallback (concrete)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayIndex (converted exactCell Filled)
open TypedSpeciesDefault (fresh fresh_length)

def floating : Element → Bool
  | .float16 | .float32 | .float64 => true
  | _ => false

theorem helper {e : Element} {half : Bool} (mem : e ∈ Family.numeric.elements half) :
    floating e = true ↔ e ∈ TypedArrayFamily.floats half := by
  cases half with
  | false =>
    have away := ((Family.numeric.admitted _ _).mp mem).2
    cases e <;> first | decide | exact False.elim (away.elim Bool.false_ne_true (fun h => h rfl))
  | true => cases e <;> decide

def small (d : Datum) := decide (d = .undef ∨ d = .number (.ofNat 0) ∨
  d = .number (.ofNat 1) ∨ d = .number (.ofNat 2))

def undefinedValue (float : Bool) : Datum :=
  .number (if float then .nan else .ofNat 0)

def stored (float : Bool) (d : Datum) :=
  if d = .undef then undefinedValue float else d

def Encodes (e : Element) (x y : Datum) : Prop :=
  ∃ d, TypedArrayWrite.scalar false x = some (.normal d) ∧
    (format e).encode (converted e d) = (format e).encode (converted e y) ∧ exactCell e y = true

variable {e : Element} {d : Datum} {xs : List Datum}

set_option maxHeartbeats 960000 in
set_option exponentiation.threshold 4096 in
theorem missing (num : (format e).big = false) :
    Encodes e .undef (stored (floating e) .undef) := by
  refine ⟨.number .nan,rfl,?_⟩
  cases e <;> first | cases num; exact ⟨rfl,rfl⟩ | cases num

theorem tiny (num : (format e).big = false) (n : Nat) (lt : n < 11) :
    Encodes e (.number (.ofNat n)) (stored (floating e) (.number (.ofNat n))) := by
  refine ⟨.number (.ofNat n),rfl,rfl,?_⟩
  have exact := TypedRABCallback.codec e lt
  rw [num] at exact
  exact exact

theorem encoded (num : (format e).big = false) (ok : small d = true) :
    Encodes e d (stored (floating e) d) := by
  rcases of_decide_eq_true ok with rfl | rfl | rfl | rfl
  · exact missing num
  · exact tiny num _ (by decide)
  · exact tiny num _ (by decide)
  · exact tiny num _ (by decide)

theorem exact_list (num : (format e).big = false) (ok : xs.all small = true) :
    (xs.map (stored (floating e))).all (exactCell e) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,_,_,cell⟩ := encoded (d:=x) num head
    exact Bool.and_eq_true_iff.mpr ⟨cell,ih tail⟩

def BytesRead (e : Element) (le : Bool) (xs : List Datum) : Prop :=
  let output := xs.map (stored (floating e))
  let w := fresh e xs.length
  (∀ x ∈ xs, Encodes e x (stored (floating e) x)) ∧
  w.length = some output.length ∧ ∃ last, Filled w le 0 output zeros last ∧
    ∀ i x, ByteConversions.atIndex output i = some x →
      (TypedArrayIndex.Snapshot.mk w le last).value i = .primitive x

theorem each {x : Datum} (ok : xs.all small = true) (mem : x ∈ xs) :
    small x = true := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp mem with rfl | rest
    · exact head
    · exact ih tail rest

theorem bytes (num : (format e).big = false) (ok : xs.all small = true) (le : Bool) :
    BytesRead e le xs := by
  obtain ⟨last,filled⟩ := TypedArrayIndex.fill (w:=fresh e xs.length) (exact_list num ok) le 0 zeros
  refine ⟨fun x mem => encoded num (each ok mem),
    by rw [List.length_map,fresh_length],last,filled,?_⟩
  intro i x cell
  have hit := filled.read cell
  rw [Nat.zero_add] at hit
  exact hit
end JsProof.Test262.TypedRABAttempt
