import Test262UsingOfDeclarations

/-!
Draft lookahead excludes a ForDeclaration when the first two
tokens are using of. The expression on the right of the separator is
the identifier of followed by computed access. Three effect-free
numeric operands evaluate left to right and only the last survives.
The resulting inner array is the sole iterable. The output array's
index zero and length are both read after the push.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UsingOf
open JsProof.Objects.Assign (indexKey)
open JsProof.Objects.Arrays (build literal lengthOf defineSlot)
open GeneratorMeta (num)
open ForOf.Sparse (step)

structure Source where
  a : Nat
  b : Nat
  c : Nat
  left : Nat
  middle : Nat
  last : Nat
  size : Nat
  expected : Nat
  deriving DecidableEq, Lean.ToExpr

def row (n : Nat) := build (some 1) 1 [some (num n)]

def matrix (q : Source) : GeneratorMeta.Store :=
  ⟨[build (some 1) 3 [some (.object 3),some (.object 4),some (.object 5)],
    {prototype := some 2},{},row q.a,row q.b,row q.c],()⟩

def inert : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)

def comma (_ _ last : Nat) := last

def select (q : Source) : Option Objects.Object := do
  let key := indexKey (comma q.left q.middle q.last)
  let (.normal (.object id),h) ← Objects.get inert (matrix q) 0 key (.object 0) 3 | none
  h.node id

theorem selected {q : Source} {id : Nat}
    (get : Objects.get inert (matrix q) 0 (indexKey q.last) (.object 0) 3 =
       some (.normal (.object id),matrix q)) :
    select q = (matrix q).node id := by
  unfold select
  dsimp only [comma]
  rw [get]
  rfl

theorem reaches (q : Source) :
    select {q with last := 0} = some (row q.a) ∧
    select {q with last := 1} = some (row q.b) ∧
    select {q with last := 2} = some (row q.c) :=
  ⟨selected (id := 3) (q := {q with last := 0})
     (show Objects.get inert (matrix q) 0 (indexKey 0) (.object 0) 3 =
       some (.normal (.object 3),matrix q) from rfl),
   selected (id := 4) (q := {q with last := 1})
     (show Objects.get inert (matrix q) 0 (indexKey 1) (.object 0) 3 =
       some (.normal (.object 4),matrix q) from rfl),
   selected (id := 5) (q := {q with last := 2})
     (show Objects.get inert (matrix q) 0 (indexKey 2) (.object 0) 3 =
       some (.normal (.object 5),matrix q) from rfl)⟩

def pushed (v : Objects.Value) : Option Objects.Object :=
  defineSlot (build (some 1) 0 []) 0 true (indexKey 0) (.fresh v)

def push (v : Objects.Value) : Option (Nat × Objects.Value) := do
  let o ← pushed v
  let (n,_) ← lengthOf o
  let (.normal value,_) ← Objects.get inert ⟨[o],()⟩ 0 (indexKey 0) (.object 0) 1 | none
  pure (n,value)

theorem inserted (v : Objects.Value) : push v = some (1,v) := rfl

structure Trace where
  target : Objects.Value
  size : Nat
  observed : Objects.Value

def runOne (o : Objects.Object) : Option Trace := do
  let (.value v,_) ← step .direct o 0 | none
  let (n,first) ← push v
  let (.done,_) ← step .direct o 1 | none
  pure ⟨v,n,first⟩

def assignment (q : Source) : Option Trace := do runOne (← select q)

theorem singleton (v : Nat) : runOne (row v) = some ⟨num v,1,num v⟩ := rfl

theorem comma_last (q : Source) :
    assignment {q with last := 2} = some ⟨num q.c,1,num q.c⟩ := by
  rw [assignment,(reaches q).2.2]
  exact singleton _

theorem projected {q : Source} {t : Trace} (small : q.last < 3) (ok : assignment q = some t) :
    t.size = 1 ∧ t.target = t.observed ∧
      ((q.last = 0 ∧ t.observed = num q.a) ∨ (q.last = 1 ∧ t.observed = num q.b) ∨
        (q.last = 2 ∧ t.observed = num q.c)) := by
  have options : q.last = 0 ∨ q.last = 1 ∨ q.last = 2 := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ small) with eq | lt
    · exact .inr (.inr eq)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | lt
    · exact .inr (.inl eq)
    exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt))
  rcases options with a | b | c
  · have step := (reaches q).1
    rw [← a] at step
    rw [assignment,step] at ok
    have eq := (Option.some.inj (ok.symm.trans (singleton q.a)))
    rw [eq]; exact ⟨rfl,rfl,.inl ⟨a,rfl⟩⟩
  · have step := (reaches q).2.1
    rw [← b] at step
    rw [assignment,step] at ok
    have eq := (Option.some.inj (ok.symm.trans (singleton q.b)))
    rw [eq]; exact ⟨rfl,rfl,.inr (.inl ⟨b,rfl⟩)⟩
  · have step := comma_last q
    rw [← c] at step
    have eq := (Option.some.inj (ok.symm.trans step))
    rw [eq]; exact ⟨rfl,rfl,.inr (.inr ⟨c,rfl⟩)⟩

end JsProof.Test262.UsingOf
