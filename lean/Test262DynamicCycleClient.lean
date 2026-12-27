import Test262DynamicCycleRead
import ObjectPrototypeWalk

/-!
The Script catches two rejections in order. Check the first Error by prototype traversal and message lookup. Then compare the second catch against the first by identity. Capture five assertion outcomes, two import addresses, the undefined Script return and one terminal successful notification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open Values
open DynamicErrored (cause Created)
open DynamicActive.Intrinsic (read key)
open Objects.Assign (bind_some_iff)

def reach : Option State := do
  let s ← first
  let s ← step plan 0 s
  let s ← step plan 0 s
  let s ← step plan 0 s
  step plan 0 s

theorem reaches : reach = some (bStarted 0) := by
  have h := trace 0
  unfold reach
  refine bind_some_iff.mpr ⟨_,h.visit,?_⟩
  refine bind_some_iff.mpr ⟨_,h.resumeA,?_⟩
  refine bind_some_iff.mpr ⟨_,h.finishA,?_⟩
  exact bind_some_iff.mpr ⟨_,h.resumeC,h.finishC⟩

-- The only throwing action is B's resumption. Allocate the object here,
-- after both fulfilled members and prior to rejection propagation.
def initialImport (message : Text) :
    Option (DynamicErrored.Failure × State × Async.Value) := do
  let s ← reach
  let f ← DynamicErrored.raise DynamicErrored.initial message
  let s ← step plan f.reason s
  let s ← step plan f.reason s
  let s ← step plan f.reason s
  return (f,← consume .entry s)

theorem thrown (message : Text) :
    initialImport message = some (cause message,caught 11,.object 11) := by
  have h := trace 11
  unfold initialImport
  refine bind_some_iff.mpr ⟨_,reaches,?_⟩
  refine bind_some_iff.mpr ⟨_,(DynamicErrored.created message).step,?_⟩
  refine bind_some_iff.mpr ⟨_,h.resumeB,?_⟩
  refine bind_some_iff.mpr ⟨_,h.rejectB,?_⟩
  refine bind_some_iff.mpr ⟨_,h.forward,?_⟩
  exact bind_some_iff.mpr ⟨_,h.read,rfl⟩

def isError (h : DynamicErrored.Heap) (id : Nat) : Option Bool := do
  let (.normal (.object prototype),t) ← read h 9 (key "prototype") | none
  let o ← t.node id
  Objects.Prototypes.walk t prototype o.prototype 4

def errorText (h : DynamicErrored.Heap) (id : Nat) : Option Text := do
  let (.normal (.primitive (.text text)),_) ← read h id (key "message") | none
  return text

def initialChecks (h : DynamicErrored.Heap) (v : Async.Value) (expected : Text) : Option Bool := do
  if v.same (.scalar .null) then return false
  let .object id := v | none
  if !(← isError h id) then return false
  return Harness.same (.text (← errorText h id)) (.text expected)

def finalChecks (earlier later : Async.Value) : Bool :=
  !later.same (.scalar .null) && later.same earlier

theorem properties (msg : Text) :
    Created msg (cause msg) ∧
    Objects.Prototypes.leads (cause msg).heap (some 10) 10 ∧
    isError (cause msg).heap 11 = some true ∧ errorText (cause msg).heap 11 = some msg :=
  ⟨DynamicErrored.created _,⟨_,rfl,Or.inl rfl⟩,rfl,rfl⟩

theorem checks_iff {msg expected} :
    initialChecks (cause msg).heap (.object 11) expected = some true ↔ msg = expected := by
  change some (Harness.same (.text msg) (.text expected)) = some true ↔ _
  rw [Option.some.injEq,Harness.same_iff,Datum.text.injEq]

theorem identity_iff {id v} : finalChecks (.object id) v = true ↔ v = .object id := by
  rw [finalChecks,Bool.and_eq_true,Async.Value.same_iff]
  constructor
  · exact fun h => h.2
  · intro same;subst v;exact ⟨rfl,rfl⟩

structure Report where
  requests : List DynamicActive.Request
  first : Async.Value
  later : Async.Value
  state : State
  script : Async.Value
  notices : List (List Async.Value)
  listener : DynamicActive.Tasks
  deriving Repr

def sent (id : Nat) (p : Text) : DynamicActive.Request := ⟨id,.literal p,p,[]⟩

def run (e : Edition) (p : Program) (msg : Text) : Option Report := do
  let (f,s,x) ← initialImport msg
  guard (← initialChecks f.heap x p.expected)
  let (t,y) ← second e s
  guard (finalChecks x y)
  let (calls,l) ← DynamicErrored.notify
  return ⟨[sent 0 p.first.path,sent 8 p.next.path],x,y,t,.scalar .undef,calls,l⟩

structure Observed (e : Edition) (p : Program) (msg : Text) (r : Report) : Prop where
  start : Trace 11
  creation : Created msg (cause msg)
  source : r.requests = [sent 0 p.first.path,sent 8 p.next.path]
  caughtMain : r.first = .object 11
  checks : initialChecks (cause msg).heap r.first p.expected = some true
  reentry : Reentered e 11
  caughtC : r.later = r.first
  same : finalChecks r.first r.later = true
  final : r.state = finalState 11
  script : r.script = .scalar .undef
  notification : r.notices = [[]] ∧ r.listener.queue = [] ∧ r.listener.unhandled = []

theorem observed (e : Edition) (p : Program) :
    ∃ r, run e p p.expected = some r ∧ Observed e p p.expected r := by
  have ok := checks_iff.mpr (rfl : p.expected = p.expected)
  let listener := (DynamicErrored.notify.getD ([],{})).2
  refine ⟨⟨[sent 0 p.first.path,sent 8 p.next.path],.object 11,.object 11,
    finalState 11,.scalar .undef,[[]],listener⟩,?_,trace _,DynamicErrored.created _,rfl,rfl,
    ok,reentered _ _,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩⟩
  unfold run
  refine bind_some_iff.mpr ⟨_,thrown _,?_⟩
  refine bind_some_iff.mpr ⟨_,ok,?_⟩
  refine bind_some_iff.mpr ⟨(),rfl,?_⟩
  refine bind_some_iff.mpr ⟨_,returns_same _ _,?_⟩
  rfl

end JsProof.Test262.DynamicCycle
