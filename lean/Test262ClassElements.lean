import Test262ClassElementsParse
import Test262ClassElementsRuntime

/-!
Closed Test262 Script profile for class field boundaries and own keys.
For dense arrays of primitive data the harness compares equal lengths
and applies SameValue to each pair in order. Every expected array is
a literal evaluated after the actual array.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Elements
open Values Objects

def sameArray : List Datum → List Datum → Bool
  | [],[] => true
  | x :: xs,y :: ys => Harness.same y x && sameArray xs ys
  | _,_ => false

theorem sameArray_iff (xs ys : List Datum) : sameArray xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true rfl rfl
    | cons => exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  | cons x xs ih =>
    cases ys with
    | nil => exact iff_of_false (by intro h; cases h) (by intro h; cases h)
    | cons y ys =>
      rw [sameArray,Bool.and_eq_true,Harness.same_iff,ih]
      constructor
      · rintro ⟨rfl,rfl⟩; rfl
      · intro eq; cases eq; exact ⟨rfl,rfl⟩

inductive Completes (c : Subject) : Store → List Comparison → Store → Prop
  | done : Completes c h [] h
  | step : sample c h a.actual = some (a.expected,next) → Completes c next rest final →
      Completes c h (a :: rest) final

def steps (c : Subject) (h : Store) : List Comparison → Option Store
  | [] => some h
  | a :: rest => do
    let (values,next) ← sample c h a.actual
    if sameArray values a.expected then steps c next rest else none

theorem steps_iff {c h xs final} : steps c h xs = some final ↔ Completes c h xs final := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons a rest ih =>
    constructor
    · intro ok
      cases hit : sample c h a.actual with
      | none => rw [steps,hit] at ok; cases ok
      | some pair =>
        obtain ⟨values,next⟩ := pair
        rw [steps,hit] at ok
        change (if sameArray values a.expected then steps c next rest else none) = _ at ok
        split at ok
        · rename_i compared
          rw [(sameArray_iff _ _).mp compared] at hit
          exact .step hit (ih.mp ok)
        · cases ok
    · intro ok
      cases ok with
      | step hit restDone =>
        rename_i next
        rw [steps,hit]
        change (if sameArray a.expected a.expected then steps c next rest else none) = _
        rw [ite_eq_left ((sameArray_iff _ _).mpr rfl)]
        exact ih.mpr restDone

theorem Completes.at_comparison {c h xs a ys final}
    (ok : Completes c h (xs ++ a :: ys) final) :
    ∃ before after, Completes c h xs before ∧
      sample c before a.actual = some (a.expected,after) ∧ Completes c after ys final := by
  induction xs generalizing h with
  | nil =>
    cases ok with
    | step seen done => exact ⟨_,_,.done,seen,done⟩
  | cons x xs ih =>
    rw [List.cons_append] at ok
    cases ok with
    | step hit done =>
      obtain ⟨before,after,pre,seen,post⟩ := ih done
      exact ⟨before,after,.step hit pre,seen,post⟩

def Program.check (p : Program) : Bool :=
  (p.subject.start.bind fun h => steps p.subject h p.assertions).isSome

def Program.success (p : Program) : Prop :=
  ∃ first final, p.subject.Ready first ∧ Completes p.subject first p.assertions final

theorem Program.check_iff (p : Program) : p.check = true ↔ p.success := by
  unfold check
  constructor
  · intro ok
    cases start : p.subject.start with
    | none => rw [start] at ok; cases ok
    | some first =>
      rw [start] at ok
      change (steps p.subject first p.assertions).isSome = true at ok
      cases result : steps p.subject first p.assertions with
      | none => rw [result] at ok; cases ok
      | some final => exact ⟨first,final,start_iff.mp start,steps_iff.mp result⟩
  · rintro ⟨first,final,start,done⟩
    rw [start_iff.mpr start]
    change (steps p.subject first p.assertions).isSome = true
    rw [steps_iff.mpr done]
    rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.assertions ≠ [] ∧ p.success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (nonempty : p.assertions ≠ []) (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,nonempty,p.check_iff.mp ok⟩

end JsProof.Test262.Classes.Elements
