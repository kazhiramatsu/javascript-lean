import Test262SmMethodYieldSlot

/-!
Each resumed key applies a full writable, enumerable, configurable own data descriptor to the original object. The second key arrives only after the first write. The final result forwards precisely the object allocated before the first yield.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodYield
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open GeneratorControl (Flow)

inductive Command where
  | allocate
  | result (v : V)
  | define (obj k : V) (n : Nat)

abbrev State := GeneratorPause.State Command Store
abbrev Body := Flow Command

def make (h : Store) (v : V) (done : Bool) := IteratorResult.create h 0 v done

def host (h : Store) : Command → Option (V × Store)
  | .allocate => some (.object h.nodes.length,(h.allocate holder).2)
  | .result v => some (.object (make h v false).1,(make h v false).2)
  | .define (.object i) (.primitive (.text s)) n => do
      pure (.undef,← put h i (.string s) (num n))
  | .define .. => none

def send (next : V → Body) (q : YieldDelegate.Request) : Body :=
  match q.method with
  | .next => next q.value
  | .leave => .stop (.returned q.value)
  | .raise => .stop (.thrown q.value)

def yielding (v : V) (next : V → Body) : Body :=
  .perform (.result v) fun i => .pause i (send next)

def last (r : Row) (o k : V) : Body :=
  .perform (.define o k r.second.literal) fun _ => .stop (.returned o)

def middle (r : Row) (o k : V) : Body :=
  .perform (.define o k r.first.literal) fun _ => yielding (num r.second.pause) (last r o)

def body (r : Row) : Body :=
  .perform .allocate fun o => yielding (num r.first.pause) (middle r o)

def next (i : Nat) (s : State) (v : V) : Option (Nat × State) := do
  guard (method s.store i (key "next") 10)
  let (.normal j,u) ← GeneratorPause.invoke host make s v | none
  pure (j,u)

def Advanced (i : Nat) (s : State) (v : V) (j : Nat) (u : State) :=
  Indexed.read s.store i (key "next") = some (.object 10) ∧
  Generator.Resumed (GeneratorPause.ops host make v i) s () (.object i) (.normal j,u)

theorem next_iff {i s v j u} : next i s v = some (j,u) ↔ Advanced i s v j u := by
  constructor
  · intro ok
    obtain ⟨_,hit,ok⟩ := unpack ok
    obtain ⟨⟨out,t⟩,step,done⟩ := unpack ok
    cases out <;> cases done
    exact ⟨method_iff.mp (guarded hit),
      (GeneratorPause.resumed_iff i).mpr (GeneratorPause.observed_iff.mp step)⟩
  · rintro ⟨hit,step⟩
    exact repack (held (method_iff.mpr hit)) (repack
      (GeneratorPause.observed_iff.mpr ((GeneratorPause.resumed_iff i).mp step)) rfl)

theorem Advanced.trace {i s v j u} (ok : Advanced i s v j u) :
    GeneratorPause.Observed host make s v (.normal j,u) :=
  (GeneratorPause.resumed_iff i).mp ok.2

def fresh (h : Store) := (h.allocate holder).2
def aResult (r : Row) (h : Store) := make (fresh h) (num r.first.pause) false
def bResult (r : Row) (h : Store) := make h (num r.second.pause) false
def aState (r : Row) (h : Store) : State :=
  ⟨.paused (send (middle r (.object h.nodes.length))),(aResult r h).2⟩
def bState (r : Row) (o : Nat) (h : Store) : State :=
  ⟨.paused (send (last r (.object o))),(bResult r h).2⟩

def Starts (r : Row) (h : Store) : State := ⟨.start (body r),h⟩

theorem initial (r : Row) (h : Store) (v : V) :
    GeneratorPause.Observed host make (Starts r h) v
      (.normal (aResult r h).1,aState r h) ∧
    (fresh h).node h.nodes.length = some holder ∧
    IteratorResult.Created (fresh h) 0 (num r.first.pause) false
      (aResult r h).1 (aState r h).store :=
  ⟨GeneratorPause.observed_iff.mp rfl,h.node_allocate _,IteratorResult.created _ _ _ _⟩

theorem second (r : Row) (h : Store) (s : Text) {t} (added : Written (aState r h).store
    h.nodes.length (.string s) (num r.first.literal) t) :
    GeneratorPause.Observed host make (aState r h) (.primitive (.text s))
      (.normal (bResult r t).1,bState r h.nodes.length t) ∧
    IteratorResult.Created t 0 (num r.second.pause) false
      (bResult r t).1 (bState r h.nodes.length t).store := by
  have writes : host (aState r h).store (.define (.object h.nodes.length)
      (.primitive (.text s)) r.first.literal) = some (.undef,t) :=
    repack (put_iff.mpr added) rfl
  refine ⟨?_,IteratorResult.created _ _ _ _⟩
  apply GeneratorPause.observed_iff.mp
  change GeneratorPause.invoke host make (aState r h) _ = _
  unfold GeneratorPause.invoke
  change (GeneratorControl.drive host (middle r (.object h.nodes.length)
    (.primitive (.text s))) (aState r h).store).bind _ = _
  rw [middle,GeneratorControl.drive,writes]
  rfl

theorem returned (r : Row) (o : Nat) (h : Store) (s : Text) {t}
    (added : Written (bState r o h).store o (.string s) (num r.second.literal) t) :
    GeneratorPause.Observed host make (bState r o h) (.primitive (.text s))
      (GeneratorPause.complete make t (.object o)) ∧
    IteratorResult.Created t 0 (.object o) true
      (make t (.object o) true).1 (make t (.object o) true).2 := by
  have writes : host (bState r o h).store (.define (.object o)
      (.primitive (.text s)) r.second.literal) = some (.undef,t) :=
    repack (put_iff.mpr added) rfl
  refine ⟨?_,IteratorResult.created _ _ _ _⟩
  apply GeneratorPause.observed_iff.mp
  unfold GeneratorPause.invoke
  change (GeneratorControl.drive host (last r (.object o) (.primitive (.text s)))
    (bState r o h).store).bind _ = _
  rw [last,GeneratorControl.drive,writes]
  rfl

end JsProof.Test262.SmMethodYield
