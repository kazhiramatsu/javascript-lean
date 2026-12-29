import Test262TypedRABSetTargetDispatch

/-!
A bounded command projects to the same packet for every element
kind. Writes are admitted only when all values are exact. Preserve
the byte store unchanged on either class of expected exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled region)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABSetSource (entries entry replace replace_length toIndex offset numeric)

open TypedRABSetSource (width)
open TypedRABOrigin (Compared)
open TypedRABSetSource.Dense (context state ops shift size route target)
open TypedArrays.Transfer (Runs choose)

def copy (r : Region) (p xs : Packet) (x : Option Nat) (expected : Expected) : Option Packet :=
  if toIndex x ≤ 10 ∧ xs.length ≤ 10 ∧ admitted xs = true then
    match r.length p.length with
    | none => none
    | some n =>
      if toIndex x+xs.length ≤ n then
        if expected = .returns then some (replace p xs (r.offset+toIndex x)) else none
      else if expected = .range then some p else none
  else none

def invoke (r : Region) (p : Packet) (arg : Argument) (x : Option Nat) (expected : Expected) :
    Option Packet :=
  match arg with
  | .array xs => copy r p xs x expected
  | .proxy =>
    if toIndex x ≤ 10 ∧ r.length p.length = none ∧ expected = .type then some p else none

inductive Called (r : Region) (e : Element) (le : Bool) (b : Block) :
    Argument → Option Nat → Expected → Block → Prop where
  | array : Copied r e le b xs x expected t → Called r e le b (.array xs) x expected t
  | proxy : Rejected r e le b x → Called r e le b .proxy x .type b

variable {r : Region} {p xs q : Packet} {e : Element} {le : Bool} {b : Block}
  {x : Option Nat} {expected : Expected}

theorem copied (image : Image e le (unpackCells p) b) (ok : copy r p xs x expected = some q) :
    ∃ t, Copied r e le b xs x expected t ∧ Image e le (unpackCells q) t := by
  rw [copy] at ok
  split at ok
  · next allow =>
    obtain ⟨shiftOK,small,safe⟩ := allow
    have prep := prepared e small safe
    cases valid : r.length p.length with
    | none => rw [valid] at ok;cases ok
    | some n =>
      rw [valid] at ok
      have live : (r.record e b).length = some n := (IteratorResize.measured image).trans valid
      have bound : n ≤ 10 := Nat.le_trans (Nat.le_add_left n r.offset)
        (Nat.le_trans (IteratorResize.room valid) (Nat.le_trans image.bound (by decide)))
      change (if toIndex x+xs.length ≤ n then
        if expected = .returns then some (replace p xs (r.offset+toIndex x)) else none
        else if expected = .range then some p else none) = some q at ok
      split at ok
      · next fits =>
        split at ok
        · next normal =>
          subst expected
          cases ok
          have room : toIndex x + (entries e xs).length ≤ n := by rw [TypedRABSetSource.width];exact fits
          obtain ⟨t,done⟩ := TypedRABSetSource.Dense.done (w:=r.record e b)
            separate live bound room (exact_rows e safe) le b.data
          exact ⟨_,.placed prep done,updated image done.writes⟩
        · cases ok
      · next over =>
        split at ok
        · next range =>
          subst expected
          cases ok
          have bad : n < toIndex x + (entries e xs).length := by
            rw [TypedRABSetSource.width];exact Nat.lt_of_not_ge over
          have short : (entries e xs).length ≤ 10 := by rw [TypedRABSetSource.width];exact small
          exact ⟨b,.excessive prep (TypedRABSetSource.Dense.literal short)
            (excessive le b separate live shiftOK short bad),image⟩
        · cases ok
  · cases ok

theorem called {arg : Argument} (image : Image e le (unpackCells p) b)
    (ok : invoke r p arg x expected = some q) :
    ∃ t, Called r e le b arg x expected t ∧ Image e le (unpackCells q) t := by
  cases arg with
  | array xs =>
    obtain ⟨t,done,last⟩ := copied (r:=r) (xs:=xs) (x:=x) (expected:=expected) image ok
    exact ⟨t,.array done,last⟩
  | proxy =>
    rw [invoke] at ok
    split at ok
    · next good =>
      obtain ⟨bound,bad,result⟩ := good
      subst expected
      cases ok
      exact ⟨b,.proxy (rejected image bad bound),image⟩
    · cases ok
end JsProof.Test262.TypedRABSetTarget
