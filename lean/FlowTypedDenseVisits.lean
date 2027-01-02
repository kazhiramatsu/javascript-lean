import FlowProfileAgreement
import FlowTypedArrayFactoryBuild
import ObjectArrayDenseTable

/-! Link the VM for the source forEach to the VM for each row body.
Row objects have distinct identities even when their contents agree. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedDenseVisits
open Objects.ArrayCallback.Dense (event events ops request)
open Objects.ArrayCallback (Event)
open Objects.ArrayCallback.Dense.Table (atRow refs heap predicate Done)
open Flow.Linear (Code require)
open DataViewFlow (Trace)
variable {A : Type} {xs : List A} {x : A} {i : Nat} {body : Nat → A → Code Unit Unit}

def logOf (xs : List A) : List Event :=
  events 1 2 0 (refs 5 xs)

theorem event_at (hit : atRow xs i = some x) (base k : Nat) :
    atRow (events 1 2 k (refs base xs)) i =
      some (event 1 2 (k+i) (.object (base+i))) := by
  induction xs generalizing i base k with
  | nil => cases hit
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [refs,events,atRow,ih (i:=i) hit,Nat.succ_add,Nat.succ_add]
      rfl

def observed (log : List Event) (i : Nat) :=
  atRow log i = some (event 1 2 i (.object (5+i)))

theorem observed_at (hit : atRow xs i = some x) : observed (logOf xs) i := by
  have seen := event_at hit 5 0
  rw [Nat.zero_add] at seen
  exact seen

def rows (log : List Event) (body : Nat → A → Code Unit Unit) : Nat → List A → Code Unit Unit
  | _,[] => .done ()
  | i,x::xs => require (atRow log i = some (event 1 2 i (.object (5+i)))) <|
      (body i x).bind fun _ => rows log body (i+1) xs

theorem suffix {log : List Event} {k : Nat} :
    Trace (rows log body k xs) () () () ↔
      ∀ i x, atRow xs i = some x → observed log (k+i) ∧ Trace (body (k+i) x) () () () := by
  induction xs generalizing k with
  | nil => exact ⟨fun _ _ _ h => (by cases h),fun _ => .refl⟩
  | cons a rest ih =>
    rw [rows,TypedArrayFactoryComposition.required,TypedArrayFactoryComposition.followed,ih]
    constructor
    · rintro ⟨ok,first,last⟩ i x hit
      cases i with
      | zero =>
        cases hit
        exact ⟨ok,first⟩
      | succ i =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact last i x hit
    · intro all
      have head := all 0 a rfl
      refine ⟨head.1,head.2,?_⟩
      intro i x hit
      rw [Nat.succ_add,← Nat.add_succ]
      exact all (i+1) x hit

theorem rows_iff : Trace (rows (logOf xs) body 0 xs) () () () ↔
    ∀ i x, atRow xs i = some x → Trace (body i x) () () () := by
  rw [suffix]
  constructor
  · intro all i x hit
    have h := (all i x hit).2
    rw [Nat.zero_add] at h
    exact h
  · intro all i x hit
    rw [Nat.zero_add]
    exact ⟨observed_at hit,all i x hit⟩

open Flow.Callback.Profile (machine execute)
variable {encode : A → Objects.Object} {left right : Objects.Object}
  {call : Objects.Calls Unit} {p : A → Bool}

def Loop (encode : A → Objects.Object) (xs : List A) (left right : Objects.Object)
    (call : Objects.Calls Unit) (p : A → Bool) :=
  let h := heap encode xs left right
  let target := ops call 2 (predicate p xs)
  Flow.VM.Trace (machine target).expand
    (Flow.VM.start (execute target (request 1 2)) ⟨h,[]⟩)
    (Flow.VM.start (.done (.ok .undef)) ⟨h,(logOf xs).reverse⟩)

theorem loop_iff : Loop encode xs left right call p ↔ Done encode xs left right call p := by
  have len : (logOf xs).length = xs.length :=
    (Objects.ArrayCallback.Dense.count ..).trans
      (Objects.ArrayCallback.Dense.Table.length _ _)
  rw [Loop,Flow.VM.execution_iff]
  have runs := @Flow.Callback.Profile.executes_iff Unit (ops call 2 (predicate p xs))
    (request 1 2) (heap encode xs left right)
    ⟨.normal .undef,heap encode xs left right,logOf xs⟩
  exact ⟨fun h => ⟨runs.mp h,len⟩,fun h => runs.mpr h.1⟩

end JsProof.Test262.TypedDenseVisits
