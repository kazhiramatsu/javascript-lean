import Test262VariableHoistCells

/-!
A missing reference fails on the right-hand side before PutValue can create an implicit property. Successful reads from the projected variable object write the identical value back. A catch that reports an unexpected error becomes a distinct abrupt result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableHoist
open Objects
open GeneratorMeta (unpack repack)

abbrev Action := TryFlow.Action Object Objects.Value
def reference : Objects.Value := .object 1
def failure : Objects.Value := .object 2

def selfAssign (x : Key) : Action := fun g =>
  match g.own x with
  | none => some (.thrown reference,g)
  | some (.data v true _ _) => do
    let t ← LexicalDynamic.put g x v
    pure (.normal (some v),t)
  | _ => none

theorem self_bound {g : Object} {x v e c} (hit : g.own x = some (.data v true e c)) :
    selfAssign x g = some (.normal (some v),g) := by
  rw [selfAssign,hit]
  have h : LexicalDynamic.put g x v = some g := by
    rw [LexicalDynamic.put,hit]
    exact congrArg some (put_same hit)
  exact repack h rfl

theorem self_missing {g : Object} {x} (absent : g.own x = none) :
    selfAssign x g = some (.thrown reference,g) := by
  rw [selfAssign,absent]

def copies : List Key → Action
  | [] => TryFlow.empty
  | [k] => selfAssign k
  | k::q::ks => BlockAbrupt.follow (selfAssign k) (copies (q::ks))

def observe (ks : List Key) : Action :=
  TryFlow.run .undef (copies ks) (some (fun _ => TryFlow.raise failure)) none

def success (g : Object) : Option (TryFlow.Outcome Object Objects.Value) :=
  some (.normal (some .undef),g)

def failed (g : Object) : Option (TryFlow.Outcome Object Objects.Value) :=
  some (.thrown failure,g)

def ready (g : Object) : List Key → Bool
  | [] => true
  | k::ks => (g.own k).isSome && ready g ks

theorem ready_iff {flag xs ks} : ready (allocate flag xs) ks = true ↔
    ∀ k ∈ ks, k ∈ xs := by
  induction ks with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons k ks ih =>
    rw [ready,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨yes,rest⟩ q member
      cases member with
      | head =>
        by_cases h : k ∈ xs
        · exact h
        · rw [absent_iff.mpr h] at yes; cases yes
      | tail _ hit => exact rest _ hit
    · intro h
      have ok := h k (.head _)
      rw [binding_iff.mpr ok]
      exact ⟨rfl,fun q hit => h q (.tail _ hit)⟩

def missing (g : Object) : Option (TryFlow.Outcome Object Objects.Value) :=
  some (.thrown reference,g)

theorem reads (flag xs q ks) :
    let g := allocate flag xs
    copies (q::ks) g = if ready g (q::ks) then success g else missing g := by
  dsimp only
  induction ks generalizing q with
  | nil =>
    rw [copies,ready]
    by_cases hit : q ∈ xs
    · have h := (binding_iff (flag := flag)).mpr hit
      rw [h]
      exact self_bound h
    · have h := (absent_iff (flag := flag)).mpr hit
      rw [h]
      exact self_missing h
  | cons k ks ih =>
    rw [copies,ready]
    by_cases hit : q ∈ xs
    · have h := (binding_iff (flag := flag)).mpr hit
      rw [h]
      have write := self_bound h
      have more := ih k
      cases eq : ready (allocate flag xs) (k::ks) with
      | true =>
        rw [eq] at more
        apply BlockAbrupt.present_wins write
        exact more
      | false =>
        rw [eq] at more
        apply BlockAbrupt.follow_iff.mpr
        exact .more (q := .thrown reference) write more
    · have h := (absent_iff (flag := flag)).mpr hit
      rw [h]
      exact BlockAbrupt.threw (self_missing h) _

theorem observation (flag xs ks) :
    let g := allocate flag xs
    observe ks g = if ready g ks then success g else failed g := by
  dsimp only
  cases ks with
  | nil => rfl
  | cons k rest =>
    rw [observe,TryFlow.run,reads]
    cases ready (allocate flag xs) (k::rest) <;> rfl

theorem success_iff {flag xs ks} :
    observe ks (allocate flag xs) = success (allocate flag xs) ↔
      ∀ k ∈ ks, k ∈ xs := by
  rw [observation,← ready_iff (flag := flag)]
  cases ready (allocate flag xs) ks with
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | false => constructor <;> intro h <;> cases h

end JsProof.Test262.VariableHoist
