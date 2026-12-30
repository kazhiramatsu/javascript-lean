import ObjectIntlDisplayVariantsColumn
import ObjectArrayDenseForEach
import ObjectForInWalk

/-!
The pristine Array and Object prototypes have no enumerable properties. In the ordinary own-key projection for-in therefore visits just the dense decimal indices. Interpret a subtag record and its diagnostic field in a separate projection at the corresponding entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayVariants
open Values (Text)
open Assign (indexKey)
open ArrayCallback.Dense (buffer)
open Options (field)
open Locales (text)

def key (i : Nat) := (Nat.toDigits 10 i).map Char.toNat
def names : Nat → Nat → List Text
  | _,0 => []
  | i,n+1 => key i :: names (i+1) n

def references : Nat → Nat → List Value
  | _,0 => []
  | i,n+1 => Value.object (i+1) :: references (i+1) n

def array (n : Nat) := buffer none (references 0 n)
def cells (n : Nat) : Heap Unit := ⟨array n::List.replicate n {},()⟩
def Order (n : Nat) :=
  ForIn.Walk ForIn.still (cells n) (ForIn.start 0) (names 0 n) (cells n)

theorem two : Order 2 := ForIn.sound (fuel:=6) rfl
theorem three : Order 3 := ForIn.sound (fuel:=7) rfl
theorem ten : Order 10 := ForIn.sound (fuel:=14) rfl

theorem numbered (start : Nat) (xs : Table) :
    (number start xs).map (fun e => key e.2) = names start xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => rw [number,List.map_cons,List.length_cons,names,ih]

theorem limited {start xs cell} (mem : cell ∈ number start xs) :
    cell.2 < start + xs.length := by
  induction xs generalizing start with
  | nil => cases mem
  | cons x xs ih =>
    rw [number,List.mem_cons] at mem
    rw [List.length_cons]
    rcases mem with rfl|later
    · exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    · rw [Nat.add_comm xs.length,← Nat.add_assoc]
      exact ih later

theorem wanted_iff {v w xs} (bound : xs.length ≤ 10) (a : v ∈ number 0 xs) (b : w ∈ number 0 xs) :
    wanted v w = true ↔ w.1.word ≠ [] ∧ key w.2 ≠ key v.2 := by
  have size : 0 + xs.length ≤ Arrays.maxLength := by rw [Nat.zero_add];exact Nat.le_trans bound (by decide)
  have low := Nat.lt_of_lt_of_le (limited a) size
  have high := Nat.lt_of_lt_of_le (limited b) size
  rw [wanted,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
  change (¬ (w.1.word.isEmpty = true)) ∧ _ ↔ _
  rw [List.isEmpty_iff]
  exact ⟨fun ⟨ne,diff⟩ => ⟨ne,fun eq => diff (Arrays.indexKey_injective high low
    (congrArg Key.string eq))⟩,fun ⟨ne,diff⟩ => ⟨ne,fun eq => diff (congrArg key eq)⟩⟩

def element (e : Entry) : Object :=
  (({} : Object).put (field "subtag") (.fresh (text e.word))).put
    (field "description") (.fresh (text e.label))
def single (e : Entry) : Heap Unit := ⟨[element e],()⟩

theorem fields_read (e : Entry) (call : Calls Unit) :
    Get call (single e) 0 (field "subtag") (.object 0) 1 (.normal (text e.word),single e) ∧
    Get call (single e) 0 (field "description") (.object 0) 1 (.normal (text e.label),single e) :=
  ⟨⟨_,.own (o:=element e) (d:=.fresh (text e.word)) rfl rfl,.data⟩,
    ⟨_,.own (o:=element e) (d:=.fresh (text e.label)) rfl rfl,.data⟩⟩

end JsProof.Objects.Intl.DisplayVariants
