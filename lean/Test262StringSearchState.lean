import Test262StringSearchLibrary

/-! A constrained extra expression reads the length of a primitive
string binding and adds or subtracts an exact small integer. Receiver
and pattern syntax on this path are side-effect free. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSearch
open Objects
open Values (Datum Text Number)
open StringScripts (Argument Statement World)

structure LengthCall where
  name : String
  receiver : Argument
  query : Argument
  variableName : String
  offset : Int
  expected : Datum
  deriving Repr, Lean.ToExpr

def LengthCall.apply (c : LengthCall) (n : Int) : Statement :=
  .invoke c.name false c.receiver [c.query,.simple (.atom (.datum (.number (.ofInt n))))]
    (.same c.expected)

inductive Term where
  | plain (s : Statement)
  | length (c : LengthCall)
  deriving Repr, Lean.ToExpr

abbrev Program := List Term

def amount (s : Text) (shift : Int) := Int.ofNat s.length + shift

def expand (h : World) : Term → Option Statement
  | .plain s => some s
  | .length c => do
    let .primitive (.text s) ← h.extra.read c.variableName | none
    let z := amount s c.offset
    if s.length ≤ 9007199254740991 ∧ c.offset.natAbs ≤ 2^53 ∧ z.natAbs ≤ 2^53
      then return c.apply z
    else none

inductive Expands (h : World) : Term → Statement → Prop where
  | plain : Expands h (.plain s) s
  | length : h.extra.read c.variableName = some (.primitive (.text s)) →
    s.length ≤ 9007199254740991 → c.offset.natAbs ≤ 2^53 →
    (Number.ofInt (amount s c.offset)).finiteUnits = some
      (decide (amount s c.offset < 0),(amount s c.offset).natAbs*2^1074) →
    Expands h (.length c) (c.apply (amount s c.offset))

theorem expanded (ok : expand h x = some s) : Expands h x s := by
  cases x with
  | plain => cases ok;exact .plain
  | length c =>
    obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next units =>
      dsimp only at rest
      split at rest
      next le =>
        cases rest
        exact .length read le.1 le.2.1 (Number.int_exact le.2.2)
      next => cases rest
    next => cases rest

def run (h : World) : Program → Option World
  | [] => some h
  | x :: xs => do
    let s ← expand h x
    if permits s then
      let t ← StringScripts.step library h s
      run t xs
    else none

inductive Runs : World → Program → World → Prop where
  | nil : Runs h [] h
  | cons : Expands h x s → Admitted s → StringScripts.Step library h s t →
      Runs t xs final → Runs h (x :: xs) final

theorem runs (ok : run h xs = some final) : Runs h xs final := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨s,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next permitted =>
      obtain ⟨t,step,tail⟩ := Assign.bind_some_iff.mp rest
      exact .cons (expanded hit) (admitted permitted) (StringScripts.step_sound step) (ih tail)
    next => cases rest

def calls (p : Program) := p.any fun x =>
  match x with | .plain (.invoke ..) | .length _ => true | _ => false

def check (p : Program) := calls p && (run StringScripts.initial p).isSome

def Verified (p : Program) :=
  library.Specified ∧ calls p = true ∧ ∃ final, Runs StringScripts.initial p final

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨called,done⟩ := Bool.and_eq_true _ _ |>.mp ok
  refine ⟨specified,called,?_⟩
  cases hit : run StringScripts.initial p with
  | none => rw [hit] at done;cases done
  | some final => exact ⟨final,runs hit⟩

end JsProof.Test262.StringSearch
