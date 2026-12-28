import Test262RegExpArrowCall

/-! Each flag iteration shadows the previous counter with a new zero.
The result and count checks complete before constructing a second
receiver on the final state of the first call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow
open Objects
open Values (Text)
open RegExpTemplate (Frame initial create Created beginLoop Began)
open Objects.Iteration
open RegExpDot (layout)
open RegExpClosures (write localVar read_back)
open StringScripts (World State)

structure Block where
  counter : String
  first : Case
  expectedCount : Nat
  alternate : Text
  second : Case
  deriving Lean.ToExpr

structure Program where
  source : Text
  flags : List Text
  body : Block
  deriving Lean.ToExpr

def reset (a : Block) (h : World) := write h a.counter (number 0)

def iteration (a : Block) (s f : Text) (h : World) : Option World := do
  let (x,v) ← create false s f (reset a h)
  let t ← checkCase a.counter a.first x v
  if counter t a.counter = some a.expectedCount then
    let (y,w) ← create false a.alternate f t
    checkCase a.counter a.second y w
  else none

structure Iteration (a : Block) (s f : Text) (h u : World) : Prop where
  starts : localVar (reset a h) a.counter = some (number 0)
  calls : ∃ x v t y w, Created false s f (reset a h) x v ∧ Checked a.counter a.first x v t ∧
    localVar t a.counter = some (number a.expectedCount) ∧
    Created false a.alternate f t y w ∧ Checked a.counter a.second y w u

theorem iteration_ok (ok : iteration a s f h = some u) : Iteration a s f h u := by
  obtain ⟨⟨x,v⟩,made,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp more
  split at rest
  next count =>
    obtain ⟨⟨y,w⟩,fresh,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨read_back ..,x,v,t,y,w,RegExpTemplate.created made,checked first,(counted count).1,
      RegExpTemplate.created fresh,checked last⟩
  next => cases rest

def visit (p : Program) : ArrayBody.Action State
  | .primitive (.text f),h => iteration p.body p.source f h
  | _,_ => none

inductive Visits (p : Program) :
    List Text → Indexed.World State → Indexed.World State → Prop where
  | done : Indexed.Step (Indexed.plain layout) w (j,t) →
      ArrayBody.finished t j → Visits p [] w t
  | next : Indexed.Step (Indexed.plain layout) w (j,t) →
      ArrayBody.active t j (RegExpTemplate.text f) → Iteration p.body p.source f t.heap u →
      Visits p fs {t with heap := u} z → Visits p (f :: fs) w z

theorem visits (ok : ArrayBody.Walk layout (visit p) (RegExpTemplate.values fs) w z) :
    Visits p fs w z := by
  induction fs generalizing w with
  | nil =>
    cases ok with
    | done step last => exact .done step last
  | cons f fs ih =>
    cases ok with
    | next step read call rest => exact .next step read (iteration_ok call) (ih rest)

def evaluateLoop (p : Program) := do
  let w ← beginLoop p.flags initial
  ArrayBody.drain layout (visit p) (RegExpTemplate.values p.flags) w

def check (p : Program) := (evaluateLoop p).isSome
def Verified (p : Program) :=
  ∃ w z, Began p.flags initial w ∧ Visits p p.flags w z ∧ z.cursor.source = none

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : evaluateLoop p with
  | none => rw [hit] at ok;cases ok
  | some z =>
    obtain ⟨w,before,done⟩ := Assign.bind_some_iff.mp hit
    have walk := ArrayBody.drained done
    exact ⟨w,z,RegExpTemplate.began before,visits walk,walk.exhausted⟩

end JsProof.Test262.RegExpArrow
