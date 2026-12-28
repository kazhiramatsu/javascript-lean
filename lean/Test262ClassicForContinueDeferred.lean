import Test262ClassicForCellsCell
import ObjectArrayLength

/-!
Deferred callbacks retain the actual lexical environments. A body increment updates a cell before copying. An increment expression runs after copying. Retaining all inner histories avoids aliasing closures from different executions of the nested loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForContinue
open ForOf.Lexical (Answer Atom Closure Memory num)
open ClassicForCells (Cell)
open JsProof.Values (Datum Text)

structure Index where
  history : Memory := ⟨.tdz,[]⟩
  value : Nat := 0

def Index.cell (x : Index) : Cell := ⟨x.history,[],false,num x.value⟩
def Index.copy (x : Index) : Index := ⟨x.cell.memory,x.value⟩
def Index.bump (x : Index) : Index := {x with value := x.value+1}
def Index.restart (x : Index) : Index := ⟨x.cell.memory,0⟩

theorem copies (x : Index) : x.copy.cell = x.cell.copy := rfl

theorem increment (x : Index) : x.cell.write (num (x.value+1)) = some x.bump.cell := rfl

def read (f : Closure) (x : Index) : Option Nat := do
  let some (.normal (.primitive (.number n))) := f.invoke x.cell.memory | none
  Objects.Arrays.asLength n

theorem read_at {f : Closure} {x : Index} {n}
    (ok : f.invoke x.cell.memory = some (.normal (num n))) (small : n ≤ Objects.Arrays.maxLength) :
    read f x = some n := by
  rw [read,ok]
  exact Objects.Arrays.asLength_natural small

theorem update_order (x : Index) (small : x.value+1 ≤ Objects.Arrays.maxLength) :
    read x.cell.capture x.copy.bump = some x.value ∧
    read x.cell.capture x.bump.copy = some (x.value+1) := by
  have first := ClassicForCells.freezes (c := x.cell) rfl (num (x.value+1))
  have second := (ClassicForCells.live_write (increment x)).1
  exact ⟨read_at first (Nat.le_trans (Nat.le_succ _) small),
    read_at (ForOf.Lexical.preserved second false (num (x.value+1))) small⟩

inductive Callback where
  | number (i : Closure)
  | marked (i : Closure)
  | pair (i j : Closure)

structure State where
  i : Index := {}
  j : Index := {}
  callbacks : List Callback := []

def digits (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat

def Callback.invoke (s : State) : Callback → Option Datum
  | .number f => do pure (.number (.ofNat (← read f s.i)))
  | .marked f => do pure (.text (102 :: digits (← read f s.i)))
  | .pair f g => do pure (.text (digits (← read f s.i) ++ 58 :: digits (← read g s.j)))

def invokeAll (s : State) : List Callback → Option (List Datum)
  | [] => some []
  | f::rest => do
    let first ← f.invoke s
    pure (first :: (← invokeAll s rest))

def mapping (s : State) := invokeAll s s.callbacks

inductive Mapped (s : State) : List Callback → List Datum → Prop
  | nil : Mapped s [] []
  | cons : f.invoke s = some v → Mapped s fs vs → Mapped s (f :: fs) (v :: vs)

theorem invoked {s fs vs} : invokeAll s fs = some vs ↔ Mapped s fs vs := by
  induction fs generalizing vs with
  | nil => exact ⟨fun h => by cases h;exact .nil,fun h => by cases h;rfl⟩
  | cons f fs ih =>
    constructor
    · intro ok
      rw [invokeAll] at ok
      obtain ⟨_,head,ok⟩ := GeneratorMeta.unpack ok
      obtain ⟨_,tail,ok⟩ := GeneratorMeta.unpack ok
      cases ok
      exact .cons head (ih.mp tail)
    · intro ok
      cases ok with
      | cons head tail => rw [invokeAll,head,ih.mpr tail];rfl

def push (s : State) (f : Callback) : State := {s with callbacks := s.callbacks ++ [f]}
def save (s : State) := push s (.number s.i.cell.capture)
def mark (s : State) := push s (.marked s.i.cell.capture)
def pair (s : State) := push s (.pair s.i.cell.capture s.j.cell.capture)

end JsProof.Test262.ClassicForContinue
