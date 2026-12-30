import Test262IntlSegmentFieldsRead
import ObjectIntlSegmentRecord
import Test262IntlSegmentWalkRealm
import ObjectArrayLength

/-!
Every partition is admissible here. Build an ordered list by successive push, preserving the callback count and bounding it by the length of the input. Prove all index assertions for every UTF-16 unit, without choosing locale data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentFields
open Values Objects


open Intl.SegmentWalk

def good (s : Text) := Strings.allowed s && decide (0 < s.length) &&
  decide (s.length ≤ Arrays.maxLength)

def Valid (s : Text) := Text.Representable s ∧ 0 < s.length ∧ s.length ≤ Arrays.maxLength

theorem valid {s} (ok : good s = true) : Valid s := by
  rw [good,Bool.and_eq_true,Bool.and_eq_true,Strings.allowed_iff,
    decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem count (g s i ps) : (run g s i ps).length ≤ (flatten ps).length := by
  induction ps generalizing i with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [run,List.length_cons,flatten,List.length_append,Nat.add_comm p.text.length]
    exact Nat.add_le_add (ih _) (Nat.succ_pos _)

def push : List Text → List Entry → List Text
  | acc,[] => acc
  | acc,e::es => push (acc ++ [e.segment]) es

def concat : List Text → Text
  | [] => []
  | s::xs => s ++ concat xs

theorem pushed (acc es) : push acc es = acc ++ es.map Entry.segment := by
  induction es generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons e es ih => rw [push,ih,List.append_assoc];rfl

theorem concatenated (es) : concat (es.map Entry.segment) = join es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.map_cons,concat,ih];rfl

structure Inspected (g : Granularity) (s : Text) (ps : List Piece) : Prop where
  yielded : Drain g s (start ps) (run g s 0 ps) ⟨s.length,[]⟩
  bounded : (run g s 0 ps).length ≤ Arrays.maxLength
  checkEach : ∀ e ∈ run g s 0 ps, Describes g s e ∧ Recorded e
  joined : concat (push [] (run g s 0 ps)) = s
  lookup : ∀ i, i < s.length → ∃ e, containing g s i 0 ps = some e ∧
    Describes g s e ∧ Recorded e ∧ e.index ≤ i ∧ i < e.index + e.segment.length

theorem inspected (g) {s} (ok : Valid s) (ps) (h : s = flatten ps) :
    Inspected g s ps := by
  obtain ⟨drain,reconstruct,proper,look⟩ := correct g s ps h
  refine ⟨drain,?_,fun e he => ⟨proper e he,recorded e⟩,?_,?_⟩
  · have b := count g s 0 ps
    rw [← h] at b
    exact Nat.le_trans b ok.2.2
  · rw [pushed,List.nil_append,concatenated,reconstruct]
  · intro i lt
    obtain ⟨e,he,descr,b,c⟩ := look i lt
    exact ⟨e,he,descr,recorded e,b,c⟩

open IntlSegments (segmentsProto segmenterId slots started toText storage ready current segmentsId
  input iteratorKey iteratorId containingId)
open IntlConstruction (access)
open GeneratorMeta (key)

/-- Use only the brand, methods and object on the initialized realm.
    The parameterized options and locale list are proved separately. -/
structure Prepared (s : Text) : Prop where
  validInput : Valid s
  acquired : Intl.Segments.segment segmentsProto slots (.object segmenterId)
    (.primitive (.text s)) started toText = some (.normal (current,storage s),ready)
  branded : Intl.Segments.brand (storage s) current = some (input s)
  indexed : access ready segmentsId (key "containing") (.object containingId)
  iterable : access ready segmentsId iteratorKey (.object iteratorId)
  numeric : IntlSegmentWalk.Visits s
  fields : ∀ g ps, s = flatten ps → Inspected g s ps

theorem prepared {s} (ok : good s = true) : Prepared s := by
  have h := IntlSegments.createdHere s
  have v := valid ok
  exact ⟨v,h.obtained,h.data,h.selected,h.iterable,IntlSegmentWalk.visits v.1,
    fun g => inspected g v⟩

end JsProof.Test262.IntlSegmentFields
