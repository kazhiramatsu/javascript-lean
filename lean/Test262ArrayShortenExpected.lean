import Test262ArrayShortenRead
import ObjectArrayShorten

/-!
The comparison array is constructed independently before calling
copyWithin. Its writes may extend its size. Local reads see all earlier
writes, while prototype reads use a separate fresh dense array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayShorten
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding finish)
open Assign (lengthKey indexKey)
open Arrays (maxLength)
open CountedLoop (value)
open Arrays.Shorten (Row cell seed resize)

def Fixture.size (s : Fixture) := max 1 s.count

def Trial.parent (t : Trial) (s : Fixture) : Nat :=
  match t.expected with
  | .inherited _ => s.size
  | _ => 0

def RefLoop.write (l : RefLoop) (proto i : Nat) (r : Row) : Row :=
  let source := if proto = 0 then r.read (i+l.offset) else (cell proto (i+l.offset)).getD .undef
  r.put (i+l.target) source

def RefLoop.run (l : RefLoop) (p : Nat) : Nat → Row → Row
  | 0,r => r
  | i+1,r => l.write p i (l.run p i r)

inductive RefLoop.Steps (l : RefLoop) (p : Nat) (r : Row) : Nat → Row → Prop where
  | start : Steps l p r 0 r
  | more {i u} : Steps l p r i u → CountedLoop.compare i l.limit = true →
      i + l.target < maxLength → i + l.offset < maxLength →
      CountedLoop.Increment i → Steps l p r (i+1) (l.write p i u)

def RefLoop.ok (l : RefLoop) := decide (l.limit ≤ 32 ∧ l.limit + l.target ≤ maxLength ∧
      l.limit + l.offset ≤ maxLength)

def RefLoop.Done (l : RefLoop) (p : Nat) (r out : Row) :=
  l.Steps p r l.limit out ∧ CountedLoop.compare l.limit l.limit = false

theorem RefLoop.done {l : RefLoop} (allowed : l.ok = true) (p : Nat) (r : Row) :
    l.Done p r (l.run p l.limit r) := by
  obtain ⟨small,writable,readable⟩ := of_decide_eq_true allowed
  have fit : l.limit ≤ 2^53 := Nat.le_trans small (by decide)
  have emits : ∀ i, i ≤ l.limit → l.Steps p r i (l.run p i r) := by
    intro i
    induction i with
    | zero => exact fun _ => .start
    | succ i ih =>
      intro next
      have lt : i < l.limit := next
      have width := Nat.le_trans (Nat.le_of_lt lt) fit
      have cmp : CountedLoop.compare i l.limit = true := by
        rw [CountedLoop.compare,Number.natural_lt width fit,decide_eq_true lt]
      exact .more (ih (Nat.le_of_lt lt)) cmp
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt _) writable)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt _) readable)
        (CountedLoop.exact_increment (Nat.le_trans next fit))
  refine ⟨emits l.limit (Nat.le_refl _),?_⟩
  rw [CountedLoop.compare,Number.natural_lt fit fit,decide_eq_false (Nat.lt_irrefl _)]

def Trial.seedSize (t : Trial) (s : Fixture) : Nat :=
  match t.expected with
  | .empty => 0
  | _ => s.size

def Trial.base (t : Trial) (s : Fixture) := resize (t.seedSize s) 0 t.size

def Expected.script : Expected → Option RefLoop
  | .empty => none
  | .localCopy l | .inherited l => some l

def Trial.allowed (t : Trial) := decide (t.size ≤ maxLength ∧ t.target ≤ maxLength) &&
  match t.expected.script with
  | none => true
  | some l => l.ok

def Trial.expectedRow (t : Trial) (s : Fixture) : Row :=
  match t.expected.script with
  | none => t.base s
  | some l => l.run (t.parent s) l.limit (t.base s)

def Trial.Prepared (t : Trial) (s : Fixture) (r : Row) : Prop :=
  t.size ≤ maxLength ∧ t.target ≤ maxLength ∧
    match t.expected.script with
    | none => r = t.base s
    | some l => l.Done (t.parent s) (t.base s) r

theorem Trial.prepared {t : Trial} (ok : t.allowed = true) (s : Fixture) :
    t.Prepared s (t.expectedRow s) := by
  rw [allowed,Bool.and_eq_true] at ok
  obtain ⟨size,target⟩ := of_decide_eq_true ok.1
  refine ⟨size,target,?_⟩
  have steps := ok.2
  rw [expectedRow]
  cases eq : t.expected.script with
  | none => rfl
  | some l =>
    rw [eq] at steps
    exact RefLoop.done steps _ _

def Matches (a b : Row) := a.size = b.size ∧ ∀ i, i < a.size → a.read i = b.read i

-- An identical sparse representation proves equality even in long
-- stretches of holes. Small arrays may instead compare every read.
def agree (a b : Row) :=
  if a = b then true
  else decide (a.size = b.size ∧ a.size ≤ 32) &&
      CountedLoop.checks (fun i => decide (a.read i = b.read i)) 0 a.size

theorem agrees {a b : Row} (ok : agree a b = true) : Matches a b := by
  rw [agree] at ok
  split at ok
  · next e => subst b; exact ⟨rfl,fun _ _ => rfl⟩
  · rw [Bool.and_eq_true,CountedLoop.checks_iff,Nat.zero_add] at ok
    exact ⟨(of_decide_eq_true ok.1).1, fun i lt => of_decide_eq_true (ok.2 i (Nat.zero_le _) lt)⟩
end JsProof.Test262.ArrayShorten
