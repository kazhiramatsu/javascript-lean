import ObjectStringEntries
import ObjectIntlDurationRowLoop

/-!
The pinned comparison helper can be called on primitive strings. Box each UTF-16 code unit and read type, value, and unit from the ordinary String/Object prototype chain. With pristine prototypes each read yields undefined. The helper distinguishes string lengths only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Characters
open Values (Text Number)
open Intl.Options (field)
open Assign (indexKey lengthKey)
open StringIndex (base material own property)

def wrapper (s : Text) := material 0 s (base (some 1) s)
def realm (s : Text) : Heap Unit := ⟨[wrapper s,{prototype:=some 2},{}],()⟩
def receiver (s : Text) : Value := .primitive (.text s)

variable {a b s : Text}

def Read (s : Text) (k : Key) (x : Value) :=
  ∀ call, Get call (realm s) 0 k (receiver s) 3 (.normal x,realm s)

theorem length (size : s.length ≤ Arrays.maxLength) : Read s lengthKey (Rows.pos s.length) := by
  intro call
  refine ⟨_,.own (o:=wrapper s) rfl (d:=.data (Rows.pos s.length) false false false) ?_,.data⟩
  rw [wrapper,StringIndex.agrees size (StringIndex.base_separate size _),own]
  rfl

theorem atIndex (size : s.length ≤ Arrays.maxLength) (i : Nat) (inRange : i < s.length) :
    Read s (indexKey i) (receiver [s[i]]) := by
  intro call
  refine ⟨_,.own (o:=wrapper s) rfl (d:=StringIndex.data s[i]) ?_,.data⟩
  rw [wrapper,StringIndex.agrees size (StringIndex.base_separate size _),own,
    StringIndex.base_separate size _ i inRange]
  exact (StringIndex.property_iff size).mpr ⟨i,inRange,rfl,rfl⟩

def Missing (s : Text) (name : String) := Read s (field name) .undef

theorem absent (u : Nat) (name : String) (miss : (wrapper [u]).own (field name) = none) :
    Missing [u] name := fun _ => ⟨_,.parent (o:=wrapper [u]) rfl miss rfl
      (.parent (o:={prototype:=some 2}) rfl rfl rfl (.missing (o:={}) rfl rfl rfl)),.absent⟩

structure Inspected (s : Text) (i : Nat) : Prop where
  unit : ∃ u, Read s (indexKey i) (receiver [u]) ∧
    Missing [u] "type" ∧ Missing [u] "value" ∧ Missing [u] "unit"

theorem inspected (size : s.length ≤ Arrays.maxLength) (i : Nat) (within : i < s.length) :
    Inspected s i :=
  ⟨s[i],atIndex size i within,absent _ _ rfl,absent _ _ rfl,absent _ _ rfl⟩

inductive Loop (a b : Text) : Nat → List Value → Prop where
  | done : Loop a b a.length []
  | next : i < a.length → Inspected a i → Inspected b i →
      (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074) →
      Loop a b (i+1) tail → Loop a b i (.undef::.undef::.undef::tail)

def checks (n : Nat) := List.replicate (3*n) Value.undef

theorem readAll (size : a.length ≤ Arrays.maxLength) (eq : a.length = b.length) :
    Loop a b 0 (checks a.length) := by
  have right : b.length ≤ Arrays.maxLength := eq ▸ size
  have aux (n i : Nat) (end_ : i+n = a.length) : Loop a b i (checks n) := by
    induction n generalizing i with
    | zero =>
      change i = a.length at end_
      rw [end_]
      exact .done
    | succ n ih =>
      have step : i < a.length := by rw [← end_,Nat.add_succ];exact Nat.lt_succ_of_le (Nat.le_add_right ..)
      have bound := Nat.le_trans step (Nat.le_trans size (show Arrays.maxLength ≤ 2^53 by decide))
      rw [checks,Nat.mul_succ]
      refine .next step (inspected size i step) (inspected right i (eq ▸ step))
        (Number.natural_exact bound) (ih (i+1) ?_)
      rw [Nat.succ_add,Nat.add_succ] at *
      exact end_
  exact aux a.length 0 (Nat.zero_add _)

structure Compared (a b : Text) : Prop where
  equalLength : a.length = b.length
  left : Read a lengthKey (Rows.pos a.length)
  right : Read b lengthKey (Rows.pos b.length)
  execution : Loop a b 0 (checks a.length)
  passed : Rows.SameSchedule (Rows.pos a.length::checks a.length) (Rows.pos b.length::checks b.length)

theorem compared_iff (size : a.length ≤ Arrays.maxLength) : Compared a b ↔ a.length = b.length := by
  refine ⟨Compared.equalLength,fun eq => ?_⟩
  exact ⟨eq,length size,length (eq ▸ size),readAll size eq,Rows.agreement (by rw [eq])⟩

theorem blind : [65] ≠ [66] ∧ Compared [65] [66] :=
  ⟨by decide,(compared_iff (by decide)).mpr rfl⟩

end Characters

end JsProof.Objects.Intl.Duration.Render
