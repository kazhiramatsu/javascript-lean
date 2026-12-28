import ObjectFunctionArguments
import ObjectArraySearchProbe

/-!
ECMA-262 (2025) §7.3.19, with the default element types. Read indices in
order without HasProperty. Each read sees the heap produced by its predecessor.
The remaining length is fixed even if a getter changes the length property.
Running out of fuel or encountering an unsupported read returns none.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.FunctionDispatch.Effects
open ArraySearch (Ops Offset toLength truncate)
open Assign (lengthKey indexKey)

variable {S : Type}

/-- A missing payload denotes a TypeError from an internal operation.
    An explicit thrown value retains its identity, including undefined. -/
def failure {A : Type} : Option Value → Completion A
  | none => .typeError
  | some e => .throwValue e

/-- A prefix of normal indexed reads. -/
inductive PrefixReads (ops : Ops S) (i : ObjectId) :
    Heap S → Nat → Nat → List Value → Heap S → Prop where
  | done : PrefixReads ops i h k 0 [] h
  | next : ops.get h i (indexKey k) = some (.normal v,s) →
      PrefixReads ops i s (k+1) n vs t → PrefixReads ops i h k (n+1) (v::vs) t

variable {ops : Ops S} {i : ObjectId} {h s t : Heap S}
  {k n budget : Nat} {xs : List Value} {error : Option Value}

theorem PrefixReads.length (seen : PrefixReads ops i h k n xs t) : xs.length = n := by
  induction seen with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

/-- Read at most fuel entries. In particular a throwing accessor may be
    observed even when the full length would exceed the available fuel. -/
def walk (ops : Ops S) (i : ObjectId) (h : Heap S) (k : Nat) :
    Nat → Nat → Option (Outcome S (List Value))
  | 0, _ => some (.normal [],h)
  | _+1, 0 => none
  | n+1, fuel+1 => do
    let step ← ops.get h i (indexKey k)
    Outcome.bind step fun v s =>
      (walk ops i s (k+1) n fuel).map (Outcome.map (v :: ·))

theorem normal_iff :
    walk ops i h k n budget = some (.normal xs,t) ↔
      n ≤ budget ∧ PrefixReads ops i h k n xs t := by
  induction n generalizing h k xs budget with
  | zero =>
    constructor
    · intro ok
      simp only [walk,Option.some.injEq,Prod.mk.injEq,Completion.normal.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨Nat.zero_le _,.done⟩
    · rintro ⟨_,seen⟩
      cases seen
      rfl
  | succ n ih =>
    cases budget with
    | zero => simp [walk]
    | succ fuel =>
      constructor
      · intro ok
        rw [walk] at ok
        obtain ⟨⟨res,s⟩,get,more⟩ := Assign.bind_some_iff.mp ok
        cases res with
        | normal v =>
          change (walk ops i s (k+1) n fuel).map _ = _ at more
          cases next : walk ops i s (k+1) n fuel with
          | none => rw [next] at more; cases more
          | some pair =>
            obtain ⟨r,u⟩ := pair
            rw [next] at more
            cases r with
            | normal vs =>
              cases more
              obtain ⟨room,rest⟩ := ih.mp next
              exact ⟨Nat.succ_le_succ room,.next get rest⟩
            | _ => cases more
        | _ => cases more
      · rintro ⟨room,seen⟩
        cases seen with
        | next get rest =>
          rw [walk,get]
          rename_i s v vs
          change (walk ops i s (k+1) n fuel).map (Outcome.map (v :: ·)) = _
          rw [ih.mpr ⟨Nat.le_of_succ_le_succ room,rest⟩]
          rfl

end JsProof.Objects.FunctionDispatch.Effects
