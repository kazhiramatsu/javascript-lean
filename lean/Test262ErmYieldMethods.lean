import Test262ErmFlow
import Test262AsyncGeneratorBrandSlots
import ObjectIteratorResult

/-!
Two sequential next requests with the ordinary generator brand. Each result is an object on the same heap as the retained resource.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmYield
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmOrder (Method)


open ErmFlow (acquire Registered registered)
open AsyncGeneratorBrand (Phase validate empty_brand)
open IteratorResult (create Created created)

abbrev lex := ErmFlow.lex

structure Program where
  resource : Method
  caller : Nat
  before : List Nat
  after : List Nat
  done : Bool
  deriving Repr, Lean.ToExpr

structure Generator where
  phase : Phase
  pending : List Nat

def initial : Generator := ⟨.start,[]⟩

/-- The caller waits for the last request before issuing another.
    Concurrent next, return and throw requests are outside this client. -/
def next (g : Generator) (s : State) : Option (Generator × Nat × State) := do
  let .normal () := validate none
    (some {context := true,state := some g.phase,queue := true}) | none
  let [] := g.pending | none
  match g.phase with
  | .start | .yielded =>
    let (id,t) := promise s
    pure (⟨.executing,[id]⟩,id,t)
  | _ => none

theorem issued {g s u id t} (ok : next g s = some (u,id,t)) :
    validate none (some {context := true,state := some g.phase,queue := true}) = .normal () ∧
    (g = initial ∨ g = ⟨.yielded,[]⟩) ∧ promise s = (id,t) ∧ u = ⟨.executing,[id]⟩ := by
  refine ⟨(empty_brand g.phase).1,?_⟩
  obtain ⟨phase,q⟩ := g
  cases q with
  | cons => cases ok
  | nil =>
    cases phase <;> try cases ok; done
    · cases ok; exact ⟨.inl rfl,rfl,rfl⟩
    · cases ok; exact ⟨.inr rfl,rfl,rfl⟩

def delivered (j : ObjectId) := Async.Outcome.fulfilled (.object j)

def after (done : Bool) : Generator :=
  ⟨if done then .completed else .yielded,[]⟩

/-- The result must be fresh and have no callable then. -/
def answer (g : Generator) (value : V) (done : Bool) (s : State) :
    Option (Generator × ObjectId × State) := do
  let ⟨.executing,[id]⟩ := g | none
  let (i,h) := create s.world 0 value done
  guard (load .async h i "then" = some .undef)
  let t ← settle {s with world := h} id (delivered i)
  pure (after done,i,t)

def Answered (g : Generator) (value : V) (done : Bool) (s : State)
    (u : Generator) (i : ObjectId) (t : State) : Prop :=
  ∃ id h, g = ⟨.executing,[id]⟩ ∧ Created s.world 0 value done i h ∧
    Reads .async h i "then" .undef ∧ settle {s with world := h} id (delivered i) = some t ∧
    u = after done

theorem answered {g value done s u i t} (ok : answer g value done s = some (u,i,t)) :
    Answered g value done s u i t := by
  obtain ⟨phase,q⟩ := g
  cases phase <;> try cases ok; done
  cases q with
  | nil => cases ok
  | cons id rest =>
    cases rest with
    | cons => cases ok
    | nil =>
      obtain ⟨_,absent,last⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨z,settled,eq⟩ := Assign.bind_some_iff.mp last
      cases eq
      exact ⟨id,_,rfl,created _ _ _ _,load_iff.mp (gate.mp absent),settled,rfl⟩

theorem no_reuse (v : V) (done : Bool) (s : State) :
    answer (after done) v done s = none := by cases done <;> rfl

theorem no_interleaving (i : Nat) (s : State) : next ⟨.executing,[i]⟩ s = none := rfl

def receive (s : State) (k : Task) (i : ObjectId) : Option State := do
  let (r,t) ← fire s k
  guard (r = delivered i)
  pure t

theorem received {s k i t} (ok : receive s k i = some t) :
    fire s k = some (delivered i,t) := by
  obtain ⟨⟨r,u⟩,head,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,same,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  rw [gate.mp same] at head
  exact head

end JsProof.Test262.ErmYield
