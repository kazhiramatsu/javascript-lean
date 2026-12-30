import Test262GeneratorPause
import ObjectIteratorResult
import Test262GeneratorMetaRealm
import NumberPrecision

/-!
A source-level yield of x++ captures the original value in a fresh ordinary result. Invoke exposes its identity and the live cell after increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCapturedGc
open Objects
open Values (Number)
open GeneratorMeta (V num Store objectProto)
open GeneratorControl (Flow)

-- A stable lexical cell and the closure, installed on first execution.
-- The store contains the temporary iterator result objects.
structure Memory where
  cell : Nat
  x : Nat
  foo : Option Nat
  heap : Store

def publish (h : Memory) : Memory := {h with foo := some h.cell}
def increment (h : Memory) : Memory := {h with x := h.x+1}

def make (h : Memory) (v : V) (done : Bool) : ObjectId × Memory :=
  let (i,t) := IteratorResult.create h.heap objectProto v done
  (i,{h with heap := t})

inductive Op where
  | capture | post | result (value : V)

def host (h : Memory) : Op → Option (V × Memory)
  | .capture => some (.undef,publish h)
  | .post => some (num h.x,increment h)
  | .result v => some (.object (make h v false).1,(make h v false).2)

def resume (tail : Flow Op) (q : YieldDelegate.Request) : Flow Op :=
  match q.method with
  | .next => tail
  | .raise => .stop (.thrown q.value)
  | .leave => .stop (.returned q.value)

def body : Nat → Flow Op
  | 0 => .stop .normal
  | n+1 => .perform .post fun value =>
    .perform (.result value) fun i => .pause i (resume (body n))

abbrev State := GeneratorPause.State Op Memory

def begin (n : Nat) (h : Memory) : State :=
  ⟨.start (.perform .capture fun _ => body n),h⟩

def after (n : Nat) (h : Memory) : State :=
  ⟨.paused (resume (body n)),(make (increment h) (num h.x) false).2⟩

def resultId (h : Memory) := h.heap.nodes.length

def finish (h : Memory) := (make h .undef true).2

def Next (s : State) (i : ObjectId) (u : State) :=
  GeneratorPause.Observed host make s .undef (.normal i,u)

theorem next_iff {s i u} :
    GeneratorPause.invoke host make s .undef = some (.normal i,u) ↔ Next s i u :=
  GeneratorPause.observed_iff

theorem caught_up (s : State) (i : ObjectId) (u : State) (id : ObjectId) :
    Generator.Resumed (GeneratorPause.ops host make .undef id) s () (.object id) (.normal i,u) ↔
      Next s i u :=
  GeneratorPause.resumed_iff id

def ready (n : Nat) (h : Memory) : State := ⟨.start (body n),h⟩

theorem captures (h : Memory) (n i : Nat) (u : State) :
    Next (begin n h) i u ↔ Next (ready n (publish h)) i u := by
  rw [← next_iff,← next_iff]
  unfold GeneratorPause.invoke
  change (GeneratorControl.drive host (.perform .capture fun _ => body n) h >>= _) = _ ↔
    (GeneratorControl.drive host (body n) (publish h) >>= _) = _
  rw [GeneratorControl.drive]
  change ((do
    let done ← GeneratorControl.drive host (body n) (publish h)
    pure (done.before Op.capture .undef)) >>= _) = _ ↔ _
  cases GeneratorControl.drive host (body n) (publish h) <;> rfl

theorem last (h : Memory) :
    Next (ready 0 h) (resultId h) ⟨.closed,finish h⟩ :=
  next_iff.mp rfl

theorem advance (n : Nat) (h : Memory) :
    Next (ready (n+1) h) (resultId h) (after n h) :=
  next_iff.mp rfl

theorem old_result (n : Nat) (h : Memory) :
    IteratorResult.Created h.heap objectProto (num h.x) false (resultId h) (after n h).store.heap :=
  IteratorResult.created _ _ _ _

theorem exhausted_result (h : Memory) :
    IteratorResult.Created h.heap objectProto .undef true (resultId h) (finish h).heap :=
  IteratorResult.created _ _ _ _

theorem stopped (h : Memory) (i : Nat) :
    Next ⟨.closed,h⟩ i ⟨.closed,finish h⟩ ↔ i = resultId h := by
  rw [← next_iff,GeneratorPause.closed]
  constructor
  · intro same
    exact (Completion.normal.inj (Prod.mk.inj (Option.some.inj same)).1).symm
  · rintro rfl; rfl

end JsProof.Test262.SmCapturedGc
