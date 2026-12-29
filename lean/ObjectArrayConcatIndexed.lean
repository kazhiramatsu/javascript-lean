import ObjectArrayConcat
import ObjectArrayIndex

/-!
A non-Array indexed source may own @@isConcatSpreadable and may
shadow its inherited length. The integer-indexed get and has methods
still use its true extent. A clean literal [] supplies the receiver,
the species constructor returns a fresh empty ordinary Array and no
other party can observe output writes before the final length set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayConcat.Indexed
open Assign (lengthKey indexKey)
open ArrayRange (Steps)
open Arrays (maxLength indexKey_parses indexKey_not_length)

structure Input where
  width : Nat
  declared : Nat
  read : Nat → Value

def Input.slot (s : Input) (j : Nat) := if j < s.width then some (s.read j) else none

structure ResultArray where
  own : Nat → Option Value
  size : Value

abbrev Memory := Heap ResultArray
def fresh : Memory := {extra := ⟨fun _ => none,.primitive (.number .posZero)⟩}

def place (h : Memory) (i : Nat) (v : Value) : Memory :=
  {h with extra := {h.extra with own := fun j => if j = i then some v else h.extra.own j}}

def resized (h : Memory) (v : Value) : Memory :=
  {h with extra := {h.extra with size := v}}

def property (s : Input) (enabled : Bool) (id : Nat) (k : Key) : Option Value :=
  match id,k with
  | 0,.symbol 0 => some .undef
  | 1,.symbol 0 => some (if enabled then .primitive (.flag true) else .undef)
  | 0,.string _ => if k = lengthKey then some (ArrayCallback.indexValue 0) else none
  | 1,.string _ => if k = lengthKey then some (ArrayCallback.indexValue s.declared)
    else k.arrayIndex.map fun i => (s.slot i).getD .undef
  | _,_ => none

def access (s : Input) (enabled : Bool) : ArraySearch.Ops ResultArray where
  box := fun _ _ => none
  get := fun h id k => (property s enabled id k).map fun v => (.normal v,h)
  has := fun h id k => if id = 1 then k.arrayIndex.map fun i => (.normal (s.slot i).isSome,h)
                        else none
  convert := fun h v => match v with
    | .primitive (.number x) => some (.normal (ArraySearch.truncate x),h)
    | _ => none

def edit (s : Input) (enabled : Bool) : ArrayEdit.Ops ResultArray where
  base := access s enabled
  allocate := fun h id n => if id = 0 ∧ n = 0 then some (.normal 2,h) else none
  create := fun h id i v => if id = 2 ∧ i < maxLength then some (.normal (),place h i v) else none
  put := fun h id k v => if id = 2 ∧ k = lengthKey then some (.normal (),resized h v) else none
  erase := fun _ _ _ => none

def ops (s : Input) (enabled : Bool) : Ops ResultArray where
  range := ⟨edit s enabled,fun _ _ => none,fun h => (.undef,h)⟩
  spreadSymbol := 0
  isArray := fun h id => some (.normal (decide (id = 0)),h)

variable {s : Input} {i : Nat}

theorem probe (lt : i < maxLength) (h : Memory) :
    ArrayEdit.probe (edit s true) h 1 i = some (.normal (s.slot i),h) := by
  have seen : (edit s true).base.has h 1 (indexKey i) =
      some (.normal (s.slot i).isSome,h) := by
    change ((indexKey i).arrayIndex.map (fun j => (Completion.normal (s.slot j).isSome,h))) = _
    rw [indexKey_parses lt]; rfl
  cases e : s.slot i with
  | none => rw [e] at seen; exact ArrayEdit.absent seen
  | some v =>
    rw [e] at seen
    refine ArrayEdit.present seen ?_
    have read : property s true 1 (indexKey i) = some v := by
      change (if indexKey i = lengthKey then some (ArrayCallback.indexValue s.declared)
        else (indexKey i).arrayIndex.map (fun j => (s.slot j).getD .undef)) = _
      rw [ite_eq_right (indexKey_not_length lt),indexKey_parses lt,Option.map_some,e];rfl
    change (property s true 1 (indexKey i)).map (fun x => (Completion.normal x,h)) = _
    rw [read];rfl

def copy (s : Input) (h : Memory) (i : Nat) :=
  match s.slot i with
  | none => h
  | some v => place h i v

theorem transfer (lt : i < maxLength) (h : Memory) :
    ArrayRange.Action.perform (ops s true).range h (.edit (.copy 1 2 i (0+i))) =
      some (.normal (),copy s h i) := by
  have read := probe (s:=s) lt h
  rw [copy]
  cases e : s.slot i with
  | none =>
    rw [e] at read
    exact copy_hole read
  | some v =>
    rw [e] at read
    rw [copy_value read,Nat.zero_add]
    exact ite_eq_left ⟨rfl,lt⟩

def tracks (s : Input) (n : Nat) (h : Memory) :=
  ∀ j, h.extra.own j = if j < n then s.slot j else none

theorem tracked {h : Memory} (before : tracks s i h) :
    tracks s (i+1) (copy s h i) := by
  intro j
  have keep : j ≠ i → (if j < i then s.slot j else none) =
      (if j < i+1 then s.slot j else none) := by
    intro ne
    by_cases lt : j < i
    · rw [ite_eq_left lt,ite_eq_left (Nat.lt_succ_of_lt lt)]
    · rw [ite_eq_right lt,ite_eq_right (fun h => lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne))]
  rw [copy]
  cases e : s.slot i with
  | none =>
    rw [before]
    by_cases eq : j = i
    · subst j; rw [ite_eq_right (Nat.lt_irrefl _),ite_eq_left (Nat.lt_succ_self _),e]
    · exact keep eq
  | some v =>
    change (if j = i then some v else h.extra.own j) = _
    by_cases eq : j = i
    · subst j; rw [ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _),e]
    · rw [ite_eq_right eq,before];exact keep eq

theorem copied (s : Input) {n : Nat} (small : n ≤ maxLength) :
    ∃ h, Steps (ops s true).range fresh ((Chunk.spread 1 n).jobs 2 0)
      (.normal (),h) ∧ tracks s n h := by
  induction n with
  | zero => exact ⟨_,.done,fun j => (ite_eq_right (Nat.not_lt_zero j)).symm⟩
  | succ i ih =>
    obtain ⟨h,ran,kept⟩ := ih (Nat.le_of_lt small)
    refine ⟨copy s h i,?_,tracked kept⟩
    rw [Chunk.jobs,List.range_succ,List.map_append]
    exact ran.append (.more (transfer small h) .done)

end JsProof.Objects.ArrayConcat.Indexed
