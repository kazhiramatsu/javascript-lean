import Test262AsyncWithMaskBody
import Test262AsyncPromise

/-!
Observable assertions and scheduling. Async clients run the lexical count assertion in the Script, before the first then handler checks callCount. The following reaction receives undefined and calls $DONE once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncWithMask
open GeneratorMeta (V num)

structure Form where
  asynchronous : Bool
  generator : Bool
  nested : Bool
  deriving DecidableEq, Lean.ToExpr

structure Program where
  form : Form
  expected : List V
  callCount : Nat
  count : Nat
  deriving Lean.ToExpr

inductive Tag where
  | checkCalls | finish
  deriving Lean.ToExpr, DecidableEq

abbrev World := Async.State Tag

inductive Event where
  | suspendedStart | next | enter | same (value : V)
  | checkedCalls (n : Nat) | checkedCount (n : Nat) | done
  deriving Lean.ToExpr, DecidableEq

def undef : Async.Value := .scalar .undef
def fulfilled (generator : Bool) : Async.Outcome :=
  .fulfilled (if generator then .object 0 else undef)

/-- The functions have no await or yield. An async generator with this
body reaches its implicit return before next() returns, resolving the
request with a fresh non-thenable result object. The first then callback
does not inspect that argument. -/
def subscribe (generator : Bool) : Option World := do
  let w ← ({} : World).alloc.settle 0 (fulfilled generator)
  let w ← w.alloc.subscribe 0 .checkCalls
  w.alloc.subscribe 1 .finish

def react (generator : Bool) (calls : Nat) (w : World) : Option (World × Event) := do
  guard w.unhandled.isEmpty
  let (tag,v) :: rest := w.queue | none
  let t := { w with queue := rest }
  match tag with
  | .checkCalls =>
    guard (decide (v = fulfilled generator))
    let u ← t.settle 1 (.fulfilled undef)
    pure (u,.checkedCalls calls)
  | .finish =>
    guard (decide (v = .fulfilled undef))
    let u ← t.settle 2 (.fulfilled undef)
    pure (u,.done)

def drain (generator : Bool) (calls : Nat) (w : World) : Option (List Event) := do
  let (w,a) ← react generator calls w
  let (w,b) ← react generator calls w
  guard (w.queue.isEmpty && w.unhandled.isEmpty)
  let some (.settled (.fulfilled v)) := w.lookup 2 | none
  guard (decide (v = undef))
  return [a,b]

theorem deferred (g : Bool) :
    ∃ w, subscribe g = some w ∧ w.unhandled = [] ∧
      w.queue = [(.checkCalls,fulfilled g)] ∧
      w.lookup 1 = some (.pending [.finish]) ∧
      ∀ calls, drain g calls w = some [.checkedCalls calls,.done] := by
  cases g <;> exact ⟨_,rfl,rfl,rfl,rfl,fun _ => rfl⟩

def before (generator : Bool) : List Event :=
  if generator then [.suspendedStart,.next,.enter] else [.enter]

def finish (f : Form) (calls : Nat) (h : Store) : Option (List Event) := do
  if f.asynchronous then
    let w ← subscribe f.generator
    let t ← bump false h
    let subsequent ← drain f.generator calls w
    pure (.checkedCount t.extra.count :: subsequent)
  else
    let first := Event.checkedCalls calls
    let t ← bump false h
    pure [first,.checkedCount t.extra.count]

def finalEvents (asyn : Bool) (calls count : Nat) : List Event :=
  if asyn then [.checkedCount count,.checkedCalls calls,.done]
  else [.checkedCalls calls,.checkedCount count]

def execute (f : Form) (global x y : V) (count callCount : Nat) :
    Option (List Event) := do
  let h ← bump false (heap true global none count)
  let (h,seen) ← flow f.nested x y h
  let events ← finish f (callCount+1) h
  return before f.generator ++ seen.map Event.same ++ events

theorem exact_trace (f : Form) (g x y : V) (n c : Nat) :
    execute f g x y n c =
      some (before f.generator ++ (observations f.nested g x y).map Event.same ++
        finalEvents f.asynchronous (c+1) (n+6)) := by
  obtain ⟨a,b,k⟩ := f
  cases a <;> cases b <;> cases k <;> rfl

def run (f : Form) := execute f (num 1) (num 10) (num 20) 0 0

def required (p : Program) : List Event :=
  before p.form.generator ++ p.expected.map Event.same ++
    finalEvents p.form.asynchronous p.callCount p.count

def check (asyn : Bool) (p : Program) : Bool :=
  decide (p.form.asynchronous = asyn) && decide (run p.form = some (required p))

end JsProof.Test262.AsyncWithMask
