import Test262AsyncPromiseTrySyntax

/-!
A callback with no formals sees one dense own entry per actual argument. For this read-only projection strict and ordinary arguments objects agree. The slice and comparison are separate operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
def index : List Async.Value → Nat → Option Async.Value
  | [],_ => none
  | v::_,0 => some v
  | _::tail,i+1 => index tail i

def slice (read : Nat → Option Async.Value) : Nat → Option (List Async.Value)
  | 0 => some []
  | n+1 => do
    let first ← read 0
    let more ← slice (fun i => read (i+1)) n
    return first::more

theorem slice_arguments (args : List Async.Value) :
    slice (index args) args.length = some args := by
  induction args with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,slice]
    change (slice (index vs) vs.length >>= _) = _
    rw [ih]
    rfl

def compare : List Async.Value → List Async.Value → Bool
  | [],[] => true
  | x::xs,y::ys => x.same y && compare xs ys
  | _,_ => false

theorem compare_iff (xs ys : List Async.Value) : compare xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => constructor <;> intro <;> rfl
    | cons => constructor <;> intro h <;> cases h
  | cons v vs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys =>
      rw [compare,Bool.and_eq_true,Async.Value.same_iff,ih]
      constructor
      · rintro ⟨rfl,rfl⟩; rfl
      · intro h
        cases h
        exact ⟨rfl,rfl⟩

def checkArgs (args expected : List Async.Value) : Bool :=
  (slice (index args) args.length).any (fun xs => compare xs expected)

theorem checkArgs_iff (args expected : List Async.Value) :
    checkArgs args expected = true ↔ args = expected := by
  rw [checkArgs,slice_arguments]
  exact compare_iff args expected

end JsProof.Test262.AsyncPromiseTry
