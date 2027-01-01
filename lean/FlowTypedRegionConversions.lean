import FlowTypedRegionFinish
import FlowDataViewOrder

/-!
The two conversion plans may read and write arbitrary state. Alignment
is checked immediately after the first conversion. A length exception
survives, even if the same conversion also detached the buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRegionComposition
open Objects TypedArrays Region Flow.Linear
open DataViewFlow (Trace)
open DataViews (Error)
variable {S : Type} {p : Input S} {s t u : S} {i : ObjectId} {start n : Nat}
  {count : Option Nat} {w : Witness} {out : Except Fault Witness}


abbrev Index (S : Type) := DataViewFlow.Coerce S Nat

structure Steps (S : Type) where
  offset : Index S
  count : Option (Index S)

def CountStep : Option (Index S) → Option (DataViews.Conversion S Nat) → Prop
  | none,none => True
  | some x,some f => DataViewFlow.Converts x f
  | _,_ => False

structure Implements (x : Steps S) (p : Input S) : Prop where
  offset : DataViewFlow.Converts x.offset p.offset
  count : CountStep x.count p.count

def length (p : Input S) (i : ObjectId) (start : Nat) : Option (Index S) → Code S Answer
  | none => observe p i start none
  | some x => x.bind fun result =>
      match result with
      | .error cause => .done (.error (.length cause))
      | .ok n => observe p i start (some n)

def aligned (p : Input S) (i : ObjectId) (start : Nat) (count : Option (Index S)) :
    Code S Answer :=
  if start % p.element.bytes ≠ 0 then .done (.error .misaligned)
  else length p i start count

def construct (p : Input S) (i : ObjectId) (x : Steps S) : Code S Answer :=
  x.offset.bind fun result =>
    match result with
    | .error cause => .done (.error (.offset cause))
    | .ok start => aligned p i start x.count

theorem aligned_eq (p : Input S) (i start : Nat) (s : S) (c : Option (Index S))
    (law : CountStep c p.count) :
    effect (aligned p i start c) s = some (afterOffset p i start s) := by
  rw [aligned,afterOffset]
  by_cases bad : start % p.element.bytes ≠ 0
  · rw [ite_eq_left bad,ite_eq_left bad]; rfl
  rw [ite_eq_right bad,ite_eq_right bad]
  cases actual : p.count with
  | none =>
    rw [actual] at law
    cases c with
    | none => exact observe_eq _ _ _ _ _
    | some => cases law
  | some f =>
    rw [actual] at law
    cases c with
    | none => cases law
    | some x =>
      rw [length,Flow.Linear.sequence,law s]
      dsimp only
      cases f s with
      | mk answer t =>
        cases answer with
        | error => rfl
        | ok n => exact observe_eq _ _ _ _ _

variable {x : Steps S}

theorem construct_eq (law : Implements x p) (i : ObjectId) (s : S) :
    effect (construct p i x) s = some (run p i s) := by
  rw [construct,Flow.Linear.sequence,law.offset,run]
  cases p.offset s with
  | mk off t =>
    cases off with
    | error => rfl
    | ok idx => exact aligned_eq _ _ _ _ _ law.count

theorem construct_iff (law : Implements x p) :
    Trace (construct p i x) s out t ↔ Constructed p i s (out,t) := by
  rw [Trace,trace_iff,construct_eq law,Option.some.injEq,run_iff]

theorem valid (law : Implements x p) (ran : Trace (construct p i x) s (.ok w) t) :
    Valid p i t w :=
  ((construct_iff law).mp ran).valid

end JsProof.Test262.TypedRegionComposition
