import Test262RegExpSplitCaptureSite
import Test262RegExpMatchCapture
import Test262RegExpClosureValue

/-! An explicit object return replaces the newly created receiver.
The actual arguments and the object allocated as this are captured
before evaluating the literal. It may carry entirely different flags. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitCapture
open Objects
open Values (Text)
open RegExpParts (Literal)
open RegExpMatch (Callback args Construct custom Custom custom_iff)
open RegExpMatchAll (Matcher)
open RegExpClosures (localVar write read_back frame)
open StringScripts (State World)

inductive Sink where
  | flags (name : String)
  | pair (self argv : String)
  deriving Lean.ToExpr

structure Body where
  sink : Sink
  returned : Literal
  deriving Lean.ToExpr

def snapshot (sink : Sink) (h : World) (self base : ObjectId) (flags : Text) :=
  match sink with
  | .flags name => write h name (.primitive (.text flags))
  | .pair name argv =>
    let (k,t) := h.allocate (Arguments.visible 0 (args base flags))
    write (write t name (.object self)) argv (.object k)

theorem captured_flags (h : World) (self base : ObjectId) (flags : Text) (name : String) :
    localVar (snapshot (.flags name) h self base flags) name = some (.primitive (.text flags)) :=
  read_back _ _ _

theorem captured_pair (distinct : argv ≠ name) (h : World) (self base : ObjectId) (flags : Text) :
    let pair := h.allocate (Arguments.visible 0 (args base flags))
    let u := snapshot (.pair name argv) h self base flags
    h.node pair.1 = none ∧
    u.node pair.1 = some (Arguments.visible 0 (args base flags)) ∧
    localVar u name = some (.object self) ∧ localVar u argv = some (.object pair.1) := by
  refine ⟨h.allocate_fresh _,h.node_allocate _,?_,read_back _ _ _⟩
  exact (frame _ argv name _ distinct).trans (read_back _ _ _)

def matcher (p : Literal) (j : ObjectId) : Matcher :=
  ⟨j,some p.pattern,some p.parsed.flags⟩

def invoke : Callback Body := fun b h self argv => do
  let [.object i,.primitive (.text f)] := argv | none
  let t := snapshot b.sink h self i f
  let (c,u) := RegExpCursor.create b.returned.parsed t
  return (.normal (matcher b.returned c.id),u)

theorem invoked (b : Body) (h : World) (self i : ObjectId) (f : Text) :
    let t := snapshot b.sink h self i f
    ∃ j u, invoke b h self (args i f) = some (.normal (matcher b.returned j),u) ∧
      t.node j = none ∧ u.node j = some StringFlags.literal ∧ u.extra = t.extra :=
  ⟨_,_,rfl,Heap.allocate_fresh _ StringFlags.literal,Heap.node_allocate _ StringFlags.literal,rfl⟩

def Site.construct (s : Site) (b : Body) : Construct := fun h c i f =>
  if c = s.fn then custom s.fn b invoke h i f else none

theorem constructed {s : Site} :
    s.construct b h c i f = some out ↔
      c = s.fn ∧ Custom s.fn b invoke h i f out := by
  rw [Site.construct]
  split
  next eq => rw [and_iff_right eq,custom_iff]
  next no =>
    constructor
    · intro bad;cases bad
    · intro bad;exact False.elim (no bad.1)

def code (p : Literal) (m : Matcher) (i : ObjectId) : Option RegExpCore.Code :=
  if i = m.id ∧ m.pattern = some p.pattern ∧ m.flags = some p.parsed.flags then
    some p.parsed.code
  else none

theorem execute_returned (p : Literal) (j : ObjectId) :
    code p (matcher p j) j = some p.parsed.code :=
  ite_eq_left ⟨rfl,rfl,rfl⟩

def Site.ops (s : Site) (src : Source) (b : Body) : RegExpSplit.Ops State :=
  ⟨RegExpMatch.operations (src.scope s.receiver) (some s.fn) (s.construct b),
   fun m => RegExpCore.dispatch RegExpSteps.ops (code b.returned m) StringMatchIterator.builtinExec,
   1,RegExpParts.budget,512⟩

end JsProof.Test262.RegExpSplitCapture
