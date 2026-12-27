import Test262CompletionsDriver

/-!
An interpreter and inductive trace agree on every admitted list
of direct eval assertions. Each transition receives the actual caller
bindings left by its predecessor. A source certificate includes every
decoded comparison in order and an exact nonzero event count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions
open GeneratorMeta (unpack repack)
variable {α : Type}

def execute (d : Driver α) (strict : Bool) (w : World) :
    List Assertion → Option (List Observation × World)
  | [] => some ([],w)
  | a :: rest => do
    let (o,u) ← one d strict w a
    let (os,t) ← execute d strict u rest
    return (o :: os,t)

inductive Sequence (d : Driver α) (strict : Bool) :
    World → List Assertion → List Observation → World → Prop
  | done : Sequence d strict w [] [] w
  | more : Step d strict w a o u → Sequence d strict u tail os t →
      Sequence d strict w (a :: tail) (o :: os) t

variable {d : Driver α} {strict : Bool} {w t : World}
  {tests : List Assertion} {events : List Observation}

theorem Sequence.replay (history : Sequence d strict w tests events t) :
    execute d strict w tests = some (events,t) := by
  induction history with
  | done => rfl
  | more step _ ih =>
    rw [execute]
    exact repack (step_iff.mpr step) (repack ih rfl)

theorem sequence_iff :
    execute d strict w tests = some (events,t) ↔ Sequence d strict w tests events t := by
  refine ⟨?_,Sequence.replay⟩
  intro h
  induction tests generalizing w events with
  | nil => cases h; exact .done
  | cons a rest ih =>
    rw [execute] at h
    obtain ⟨⟨o,u⟩,first,h⟩ := unpack h
    obtain ⟨⟨os,v⟩,tail,h⟩ := unpack h
    cases h
    exact .more (step_iff.mp first) (ih tail)

theorem Sequence.deterministic (x : Sequence d strict w tests events t)
    {events' t'} (y : Sequence d strict w tests events' t') : events = events' ∧ t = t' := by
  cases Option.some.inj (x.replay.symm.trans y.replay)
  exact ⟨rfl,rfl⟩

theorem Sequence.length (history : Sequence d strict w tests events t) :
    events.length = tests.length := by
  induction history with
  | done => rfl
  | more _ _ ih => exact congrArg Nat.succ ih

private theorem cons_eq {β : Type} {x y : β} {xs ys : List β}
    (first : x = y) (rest : xs = ys) : x :: xs = y :: ys := by
  cases first
  cases rest
  rfl

theorem Sequence.values (history : Sequence d strict w tests events t) :
    events.map (fun e => e.actual.datum) = tests.map (fun a => a.expected.datum) ∧
    events.map Observation.message = tests.map (fun a => a.message.success) := by
  induction history with
  | done => exact ⟨rfl,rfl⟩
  | more step _ ih =>
    exact ⟨cons_eq step.agrees ih.1,cons_eq step.message ih.2⟩

theorem Sequence.strict_frame (history : Sequence d true w tests events t)
    (inline : ∀ a ∈ tests, a.sink = .direct) : t.globals = w.globals := by
  induction history with
  | done => rfl
  | more step _ ih =>
    exact (ih (fun _ hit => inline _ (.tail _ hit))).trans (step.strict_frame (inline _ (.head _)))

def check (d : Driver α) (strict : Bool) (tests : List Assertion) :=
  (execute d strict {} tests).isSome

def both (d : Driver α) (tests : List Assertion) :=
  check d false tests && check d true tests

theorem checked : check d strict tests = true ↔ ∃ os u, Sequence d strict {} tests os u := by
  rw [check]
  constructor
  · intro yes
    cases h : execute d strict {} tests with
    | none => rw [h] at yes; cases yes
    | some pair => exact ⟨pair.1,pair.2,sequence_iff.mp h⟩
  · rintro ⟨os,u,h⟩
    rw [h.replay]
    rfl

def Pass (d : Driver α) (strict : Bool) (source : String) : Prop :=
  ∃ ts tests os u, LexedWith lexAll strict source ts ∧ parse ts = some tests ∧
    Sequence d strict {} tests os u

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some tests)
    (ok : check d strict tests = true) : Pass d strict (script strict src) := by
  obtain ⟨os,u,done⟩ := checked.mp ok
  exact ⟨ts,tests,os,u,lexedWith lexAll bind comment tokens strict,read,done⟩

theorem pass_both {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some tests)
    (ok : both d tests = true) (strict : Bool) : Pass d strict (script strict src) := by
  rw [both,Bool.and_eq_true] at ok
  cases strict with
  | true => exact pass bind comment tokens read ok.2
  | false => exact pass bind comment tokens read ok.1

theorem Pass.replay {source} (p : Pass d strict source) :
    ∃ ts tests, LexedWith lexAll strict source ts ∧ parse ts = some tests ∧
      check d strict tests = true := by
  obtain ⟨ts,xs,ys,u,lexed,read,h⟩ := p
  exact ⟨ts,xs,lexed,read,checked.mpr ⟨ys,u,h⟩⟩

theorem Pass.observed {source} (p : Pass d strict source) :
    ∃ ts tests os u, LexedWith lexAll strict source ts ∧ parse ts = some tests ∧
      Sequence d strict {} tests os u ∧ tests ≠ [] ∧ os.length = tests.length ∧
      os.map (fun e => e.actual.datum) = tests.map (fun a => a.expected.datum) ∧
      os.map Observation.message = tests.map (fun a => a.message.success) := by
  obtain ⟨ts,xs,ys,u,lexed,read,h⟩ := p
  exact ⟨ts,xs,ys,u,lexed,read,h,nonempty read,h.length,h.values⟩

end JsProof.Test262.Completions
