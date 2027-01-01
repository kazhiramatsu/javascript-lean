import FlowCompletionStep

/-!
The profile's full list of direct-eval observations is a stack machine
execution on the same bindings. Each nested evaluation is a real request.
Both directions preserve completion, messages, event order and globals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CompletionComposition
open Completions (Assertion Observation Driver Sequence)
open Flow (Runs)
variable {α : Type}

def sequence (d : Driver α) (strict : Bool) : List Assertion → Program α (List Observation)
  | [] => .done []
  | a :: rest =>
    (assertion d strict a).bind fun o =>
      (sequence d strict rest).bind fun later => .done (o :: later)

variable {d : Driver α} {strict : Bool} {w t : Realm}
  {tests : List Assertion} {events : List Observation}

theorem sequence_iff : Runs (machine d strict) (sequence d strict tests) w events t ↔
    Sequence d strict w tests events t := by
  induction tests generalizing w events with
  | nil =>
    rw [sequence]
    constructor
    · intro h; cases h; exact .done
    · intro h; cases h; exact .done
  | cons a tail ih =>
    rw [sequence,Runs.bind_iff]
    constructor
    · rintro ⟨o,u,first,more⟩
      obtain ⟨os,final,steps,last⟩ := Runs.bind_iff.mp more
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
      exact .more (assertion_iff.mp first) (ih.mp steps)
    · intro seen
      cases seen with
      | more first later =>
        exact ⟨_,_,assertion_iff.mpr first,Runs.bind_iff.mpr ⟨_,_,ih.mpr later,.done⟩⟩

def Evaluates (d : Driver α) (strict : Bool) (w : Realm) (tests : List Assertion)
    (events : List Observation) (t : Realm) : Prop :=
  Flow.VM.Trace (expansion d strict)
    (Flow.VM.start (sequence d strict tests) w) (Flow.VM.start (.done events) t)

theorem evaluates_iff :
    Evaluates d strict w tests events t ↔ Sequence d strict w tests events t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem execute_iff : Evaluates d strict w tests events t ↔
    Completions.execute d strict w tests = some (events,t) :=
  evaluates_iff.trans Completions.sequence_iff.symm

theorem append {xs ys : List Assertion} {left right : List Observation} {u : Realm}
    (first : Evaluates d strict w xs left t) (next : Evaluates d strict t ys right u) :
    Evaluates d strict w (xs ++ ys) (left ++ right) u := by
  have a := evaluates_iff.mp first
  have b := evaluates_iff.mp next
  clear first next
  apply evaluates_iff.mpr
  induction a with
  | done => exact b
  | more head _ ih => exact .more head (ih b)

theorem split {xs ys : List Assertion}
    (all : Evaluates d strict w (xs ++ ys) events t) :
    ∃ u left right, events = left ++ right ∧
      Evaluates d strict w xs left u ∧ Evaluates d strict u ys right t := by
  induction xs generalizing w events with
  | nil => exact ⟨w,[],events,rfl,evaluates_iff.mpr .done,all⟩
  | cons x xs ih =>
    cases evaluates_iff.mp all with
    | more first later =>
      obtain ⟨u,l,r,rfl,left,right⟩ := ih (evaluates_iff.mpr later)
      exact ⟨u,_ :: l,r,rfl,evaluates_iff.mpr (.more first (evaluates_iff.mp left)),right⟩

def Pass (d : Driver α) (strict : Bool) (src : String) : Prop :=
  ∃ ts tests events t, LexedWith Completions.lexAll strict src ts ∧
    Completions.parse ts = some tests ∧ Evaluates d strict {} tests events t

theorem pass_iff {src : String} : Pass d strict src ↔ Completions.Pass d strict src := by
  constructor
  · rintro ⟨ts,tests,events,t,lex,read,run⟩
    exact ⟨ts,tests,events,t,lex,read,evaluates_iff.mp run⟩
  · rintro ⟨ts,tests,events,t,lex,read,run⟩
    exact ⟨ts,tests,events,t,lex,read,evaluates_iff.mpr run⟩

end JsProof.Test262.CompletionComposition
