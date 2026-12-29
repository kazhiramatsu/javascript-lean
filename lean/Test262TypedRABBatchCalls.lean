import Test262TypedRABBatchGate
import Test262TypedRABBatchSteps
import Test262TypedRABBatchCopy

/-!
The operands here are primitive and the buffer is unshared, with no
interleaved resize during a call. Capture a method's length and
interval using the typed-array operations before executing it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

open TypedArrays.Ranges (Request Plan prepare Runs)
open TypedArrayFamily (projection address inherited)
open TypedArrayBrands (Entry resolve)
open TypedRange (operations ordinary start)

open TypedArrays.Ranges (live)
open ArrayRange (Copy)

def makeCopy (i j : Nat) (k : Option Nat) : Request :=
  .copyWithin (num i) (num j) ((k.map num).getD .undef)

def makeFill (big : Bool) (x : Nat) : Option (Nat × Nat) → Request
  | none => .fill (emitted big x) .undef .undef
  | some (i,j) => .fill (emitted big x) (num i) (num j)

inductive Motion where
  | values (seq : List Update)
  | bytes (c : Copy)

abbrev Answer := Option (Outcome (List TypedRange.Event) Plan)

def move (n : Nat) : Answer → Option Motion
  | some (.normal (.copyWithin c k),_) =>
    if k = n ∧ live c n = c.count then some (.bytes c) else none
  | _ => none

def overwrite (big : Bool) (x : Nat) : Answer → Option Motion
  | some (.normal (.fill v a z),_) =>
    if Objects.Value.primitive v = emitted big x then some (.values (fillSteps a z x)) else none
  | _ => none

def plan (big : Bool) (n : Nat) : Job → Option Motion
  | .reverse => some (.values (reverseSteps n))
  | .copy i j k => move n (capture big n (makeCopy i j k))
  | .fill x args => overwrite big x (capture big n (makeFill big x args))

inductive Planned (r : Region) (e : Element) (b : Block) (n : Nat) : Job → Motion → Prop where
  | reverse : Planned r e b n .reverse (.values (reverseSteps n))
  | copy : Captured r e b (makeCopy i j k) (.copyWithin c n) → live c n = c.count →
      Planned r e b n (.copy i j k) (.bytes c)
  | fill : Captured r e b (makeFill (format e).big x args) (.fill (scalar e x) a z) →
      Planned r e b n (.fill x args) (.values (fillSteps a z x))

variable {r : Region} {s t : Buffer} {b d : Block} {e : Element} {le : Bool}
  {n : Nat} {job : Job} {a : Motion}

theorem planned (dim : (r.record e b).length = some n) (ok : plan (format e).big n job = some a) :
    Planned r e b n job a := by
  cases job with
  | reverse => cases ok;exact .reverse
  | copy i j k =>
    rw [plan] at ok
    cases hr : capture (format e).big n (makeCopy i j k) with
    | none => rw [hr] at ok;cases ok
    | some out =>
      rw [hr] at ok
      obtain ⟨reply,state⟩ := out
      cases reply with
      | normal p =>
        cases p with
        | copyWithin c m =>
          rw [move] at ok
          split at ok
          · next pass =>
            obtain ⟨rfl,whole⟩ := pass
            cases ok
            exact .copy (captured dim hr) whole
          · cases ok
        | _ => cases ok
      | _ => cases ok
  | fill x args =>
    rw [plan] at ok
    cases hr : capture (format e).big n (makeFill (format e).big x args) with
    | none => rw [hr] at ok;cases ok
    | some out =>
      rw [hr] at ok
      obtain ⟨reply,state⟩ := out
      cases reply with
      | normal p =>
        cases p with
        | fill v i j =>
          rw [overwrite] at ok
          split at ok
          · next pass =>
            have eq : v = scalar e x := Objects.Value.primitive.inj pass
            subst v
            cases ok
            exact .fill (captured dim hr)
          · cases ok
        | _ => cases ok
      | _ => cases ok

def execute (r : Region) (s : Buffer) (n : Nat) : Motion → Option Buffer
  | .values seq => perform r s seq
  | .bytes c => some (moved r s c n)

def Executed (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (n : Nat) (t : Buffer) (d : Block) : Motion → Prop
  | .values seq => Updated r e le s b seq t d
  | .bytes c => Transferred r b e c n ∧ t = moved r s c n ∧ d = backing r b e c n

theorem executed (image : Image e le s b) (valid : r.length s.size = some n)
    (p : Planned r e b n job a) (ok : execute r s n a = some t) :
    ∃ d, Executed r s e le b n t d a ∧ Image e le t d := by
  cases p with
  | reverse => exact performed (ops:=reverseSteps n) image ok
  | fill => exact performed image ok
  | copy _ whole =>
    cases ok
    exact ⟨_,⟨transferred _ _ _ whole,rfl,rfl⟩,copied image valid _⟩
end JsProof.Test262.TypedRABBatch
