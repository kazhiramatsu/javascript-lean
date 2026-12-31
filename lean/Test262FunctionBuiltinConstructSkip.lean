import Test262FunctionBuiltinConstructNew

/-! First matching index on a fresh dense string literal array, using
UTF-16 strict equality. The guard uses the Number returned by indexOf. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinConstruct
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open FunctionBuiltinPrototype (Tag constructors Visits visits globals functionPrototype)

def forbidden := [ascii "constructor",ascii "arguments",ascii "caller"]

inductive SearchName (x : Text) : Nat → List Text → Int → Prop where
  | miss : SearchName x i [] (-1)
  | first : x = y → SearchName x i (y::ys) (.ofNat i)
  | next : x ≠ y → SearchName x (i+1) ys j → SearchName x i (y::ys) j

def location (x : Text) : Int :=
  if x = ascii "constructor" then 0 else
  if x = ascii "arguments" then 1 else
  if x = ascii "caller" then 2 else -1

def skip (x : Text) := (Number.ofInt (location x)).ge (.ofInt 0)

theorem position (x : Text) : SearchName x 0 forbidden (location x) := by
  unfold location
  split
  · exact .first ‹_›
  · refine .next ‹_› ?_
    split
    · exact .first ‹_›
    · refine .next ‹_› ?_
      split
      · exact .first ‹_›
      · exact .next ‹_› .miss

theorem first_hit (a : SearchName x i xs j) (b : SearchName x i xs k) : j = k := by
  induction a generalizing k with
  | miss => cases b; rfl
  | first yes =>
    cases b with
    | first => rfl
    | next no _ => exact False.elim (no yes)
  | next no _ ih =>
    cases b with
    | first yes => exact False.elim (no yes)
    | next _ rest => exact ih rest

theorem skipped (x : Text) : skip x = true ↔ x ∈ forbidden := by
  unfold skip location forbidden
  split
  · exact ⟨fun _ => List.mem_cons.mpr (.inl ‹_›),fun _ => rfl⟩
  · split
    · exact ⟨fun _ => List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl ‹_›))),fun _ => rfl⟩
    · split
      · exact ⟨fun _ => List.mem_cons.mpr (.inr (List.mem_cons.mpr
          (.inr (List.mem_cons.mpr (.inl ‹_›))))),fun _ => rfl⟩
      · constructor
        · intro impossible; cases impossible
        · intro hit
          have miss {xs : List Text} {y} (no : x ≠ y) (hy : x ∈ y::xs) : x ∈ xs :=
            (List.mem_cons.mp hy).resolve_left no
          have rest := miss ‹x ≠ ascii "constructor"› hit
          have last := miss ‹x ≠ ascii "arguments"› rest
          cases miss ‹x ≠ ascii "caller"› last

end JsProof.Test262.FunctionBuiltinConstruct
