import Test262TypedArrayWriteState
import Test262TypedCtorNewPrepare
import ObjectBufferReplay

/-!
ECMA-262 2025, 10.4.5.18 and 25.1.3.16–17. Convert primitive values
to a typed column. Each output is determined by the element codec, not
by the input literal's syntax. Trapping and unsupported conversions
have no successful witness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedColumn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedCtorNew (Source)
open TypedArrayIndex (region converted successive)
open DataViews (Update History Encoding Admits replay recorded)
open TypedArrayResize (format)

def lane (e : Element) (raw : Datum) : Option Datum := do
  let .normal d ← TypedArrayWrite.scalar (TypedArrayWrite.isBig e) raw | none
  let (n,_) ← (format e).encode (converted e d)
  let .primitive value := (format e).decode n | none
  return value

inductive Converts (e : Element) (raw result : Datum) : Prop where
  | primitive : TypedArrayWrite.scalar (TypedArrayWrite.isBig e) raw = some (.normal d) →
    (format e).encode (converted e d) = some (n,flagged) →
    (format e).decode n = .primitive result → Converts e raw result

variable {e : Element} {raw result : Datum}

theorem lane_iff : lane e raw = some result ↔ Converts e raw result := by
  constructor
  · intro ok
    obtain ⟨r,converted,ok⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal d =>
      obtain ⟨⟨n,flagged⟩,encoded,ok⟩ := Assign.bind_some_iff.mp ok
      dsimp only at ok
      cases right : (format e).decode n with
      | primitive d =>
        rw [right] at ok
        cases ok
        exact .primitive converted encoded right
      | _ => rw [right] at ok;cases ok
    | _ => cases ok
  · intro ok
    cases ok with
    | primitive conv enc read =>
      rw [lane,conv]
      dsimp only [Bind.bind,Option.bind]
      rw [enc];dsimp only
      rw [read];rfl

theorem Converts.unique {other : Datum} (a : Converts e raw result)
    (b : Converts e raw other) : result = other :=
  Option.some.inj ((lane_iff.mpr a).symm.trans (lane_iff.mpr b))

def normalize (e : Element) : Column → Option Column
  | [] => some []
  | x::xs => do return (← lane e x)::(← normalize e xs)

inductive Normalized (e : Element) : Column → Column → Prop where
  | nil : Normalized e [] []
  | cons : Converts e x y → Normalized e xs ys → Normalized e (x::xs) (y::ys)

variable {xs ys : Column}

theorem normalize_iff : normalize e xs = some ys ↔ Normalized e xs ys := by
  constructor
  · intro ok
    induction xs generalizing ys with
    | nil => cases ok;exact .nil
    | cons x xs ih =>
      rw [normalize] at ok
      obtain ⟨_,head,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,rest,done⟩ := Assign.bind_some_iff.mp tail
      cases done
      exact .cons (lane_iff.mp head) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | cons front _ rest =>
      rw [normalize,lane_iff.mpr front]
      dsimp only [Bind.bind,Option.bind]
      rw [rest];rfl

theorem Normalized.length (row : Normalized e xs ys) : ys.length = xs.length := by
  induction row with
  | nil => rfl
  | cons _ _ rest => exact congrArg Nat.succ rest

theorem Normalized.nth (row : Normalized e xs ys) {i : Nat}
    (seen : atIndex xs i = some raw) :
    ∃ result, atIndex ys i = some result ∧ Converts e raw result := by
  induction row generalizing i with
  | nil => cases seen
  | cons front _ rest =>
    cases i with
    | zero => cases seen;exact ⟨_,rfl,front⟩
    | succ i => exact rest seen
end JsProof.Test262.TypedColumn
