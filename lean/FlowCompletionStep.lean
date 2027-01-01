import FlowMachine
import Test262CompletionsSequence

/-!
Compose direct-eval assertions with explicit requests for the selected
profile's nested-script evaluator. The request enters the prepared
environment, returns the exact completion and state, and restores the
outer bindings. The caller checks the completion and expected value
before publishing the observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CompletionComposition
open Completions (Assertion Observation Driver Sink Step)
open Flow (Plan Runs System)
abbrev Realm := Completions.World
abbrev Answer := Completions.Completion × Completions.State

structure Request (α : Type) where
  sink : Sink
  program : α

abbrev Program (α A : Type) := Plan Realm (Request α) Answer A

variable {α : Type}

def expansion (d : Driver α) (strict : Bool) (r : Request α) : Program α Answer :=
  .read fun w =>
    let start := w.publish r.sink .undef
    let lex := d.lexical r.program
    match d.eval r.program (start.enter strict lex) with
    | none => .blocked "nested evaluation unavailable"
    | some (c,s) => .write (start.leave strict lex s) (.done (c,s))

def machine (d : Driver α) (strict : Bool) : System Realm (Request α) Answer :=
  Flow.plain (expansion d strict)

def record (a : Assertion) (ans : Answer) : Program α Observation :=
  if ans.1.kind = .normal then
    if Harness.same ans.1.asValue.datum a.expected.datum then
      .read fun w => .write (w.publish a.sink ans.1.asValue) (.done (a.observe ans.1 ans.2))
    else .blocked "different comparison result"
  else .blocked "unexpected abrupt completion"

def assertion (d : Driver α) (strict : Bool) (a : Assertion) : Program α Observation :=
  match Completions.nested a.text with
  | none => .blocked "nested tokenization failed"
  | some ts =>
    match d.read strict ts with
    | none => .blocked "nested grammar unsupported"
    | some p => .request ⟨a.sink,p⟩ (record a)

variable {d : Driver α} {strict : Bool} {w t : Realm} {a : Assertion} {o : Observation}

theorem entered {r : Request α} {c s} :
    Runs (machine d strict) (expansion d strict r) w (c,s) t ↔
      d.eval r.program ((w.publish r.sink .undef).enter strict (d.lexical r.program)) = some (c,s) ∧
      t = (w.publish r.sink .undef).leave strict (d.lexical r.program) s := by
  rw [expansion,Runs.read_iff]
  dsimp only
  cases hit : d.eval r.program ((w.publish r.sink .undef).enter strict (d.lexical r.program)) with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some pair =>
    obtain ⟨v,u⟩ := pair
    rw [Runs.write_iff,Runs.done_iff]
    constructor
    · rintro ⟨same,rfl⟩; cases same; exact ⟨rfl,rfl⟩
    · rintro ⟨same,rfl⟩; cases same; exact ⟨rfl,rfl⟩

theorem observed {c s} :
    Runs (machine d strict) (record a (c,s)) w o t ↔
      c.kind = .normal ∧ c.asValue.datum = a.expected.datum ∧ o = a.observe c s ∧
      t = w.publish a.sink c.asValue := by
  rw [record]
  dsimp only
  constructor
  · intro ran
    split at ran
    · next norm =>
      split at ran
      · next same =>
        obtain ⟨eq,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp ran))
        exact ⟨norm,(Harness.same_iff _ _).mp same,eq.symm,rfl⟩
      · cases ran
    · cases ran
  · rintro ⟨norm,same,rfl,rfl⟩
    rw [ite_eq_left norm,ite_eq_left ((Harness.same_iff _ _).mpr same)]
    exact .read (.write .done)

theorem assertion_iff :
    Runs (machine d strict) (assertion d strict a) w o t ↔ Step d strict w a o t := by
  rw [assertion]
  constructor
  · intro ran
    cases ts : Completions.nested a.text with
    | none => rw [ts] at ran; cases ran
    | some tokens =>
      rw [ts] at ran
      dsimp only at ran
      cases prog : d.read strict tokens with
      | none => rw [prog] at ran; cases ran
      | some p =>
        rw [prog] at ran
        obtain ⟨_,⟨c,s⟩,u,body,after⟩ := Runs.request_iff.mp ran
        obtain ⟨inside,rfl⟩ := entered.mp body
        obtain ⟨norm,same,rfl,rfl⟩ := observed.mp after
        exact ⟨⟨tokens,p,s,ts,prog,inside,rfl,rfl⟩,norm,rfl,same⟩
  · intro accepted
    obtain ⟨ts,p,s,lex,parsed,body,eq,final⟩ := accepted.computation
    rw [lex]
    dsimp only
    rw [parsed]
    refine .request trivial (entered.mpr ⟨body,rfl⟩) (observed.mpr ⟨accepted.normal,?_,eq,?_⟩)
    · exact accepted.value ▸ accepted.agrees
    · rw [final,accepted.value]

end JsProof.Test262.CompletionComposition
