import Test262IteratorHTMLDDAFilterSpread

/-! A fresh identity arrow is created after resolving filter.
The for-of loop obtains @@iterator and next only once. The body
shifts the separate source array between helper resumptions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorHTMLDDAFilter
open Objects Iteration
open GeneratorMeta (V key guarded)
open IteratorTrace (Cell Memory data nextFn)
open IteratorForeign (access Read read)
open IteratorStream (identityFn iteratorKey)
open IteratorResult (doneKey valueKey)
open IteratorMapped (Base openArray Opened opened)
open IteratorConsumer (beginHelper Began began)
open IteratorGuest (context)
open Keyed.Constructor (nextKey)
open Assignment.Closing (Hooks)

def calls (b : Base) (fn : ObjectId) : Hooks Cell :=
  let base := IteratorHTMLDDA.ops b
  ⟨fun i self args h => if i = fn then IteratorHTMLDDA.consume h self args
    else base.call i self args h,
   fun h i => decide (i = fn) || base.callable h i⟩

theorem arrow (b fn h v n) : HTMLDDA.Returned (calls b fn) IteratorHTMLDDA.slot fn v n h v h := by
  unfold HTMLDDA.Returned calls
  dsimp only
  rw [ite_eq_left (show fn = fn from rfl)]
  rfl

structure Handle where
  base : Base
  fn : ObjectId
  helper : ObjectId
  deriving Repr, Lean.ToExpr

def Handle.ops (p : Handle) := calls p.base p.fn
def filterId := IteratorPlan.Method.filter.id

def begin (h : Memory) (array : ObjectId) : Option (Handle × Memory) := do
  let (b,t) ← openArray h array none
  guard (access t b.source (key "filter") (.object filterId))
  let (fn,u) := t.allocate IteratorShape.ordinaryFunction
  let (j,z) ← beginHelper (context (calls b fn)) .filter u b.source (.object fn)
  return (⟨b,fn,j⟩,z)

def Begun (h : Memory) (array : ObjectId) (p : Handle) (z : Memory) := ∃ t u,
  Opened h array none p.base t ∧ Read t p.base.source (key "filter") (.object filterId) ∧
  t.allocate IteratorShape.ordinaryFunction = (p.fn,u) ∧
  Began (context p.ops) .filter u p.base.source (.object p.fn) p.helper z

theorem begun {h a p z} (ok : begin h a = some (p,z)) : Begun h a p z := by
  unfold begin at ok
  obtain ⟨⟨_,_⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨_,_,opened made,read (guarded got),rfl,began ran⟩

def acquire (p : Handle) (h : Memory) :=
  access h p.helper iteratorKey (.object identityFn) && access h p.helper nextKey (.object nextFn)

def Acquired (p : Handle) (h : Memory) :=
  Read h p.helper iteratorKey (.object identityFn) ∧
  IteratorStream.call IteratorShape.ordinary identityFn (.object p.helper) [] h =
    (.normal (.object p.helper),h) ∧ Read h p.helper nextKey (.object nextFn)

theorem acquired {p h} (ok : acquire p h = true) : Acquired p h := by
  obtain ⟨got,hit⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨read got,IteratorStream.identity _ _ _,read hit⟩

def request (p : Handle) (h : Memory) : Option (ObjectId × Memory) := do
  let (.normal (.object j),t) ← IteratorTrace.dispatch p.ops h p.helper .next | none
  guard (!(data t).invalid)
  return (j,t)

def Requested (p : Handle) (h : Memory) (j : ObjectId) (t : Memory) :=
  IteratorTrace.Dispatched p.ops h p.helper .next (.normal (.object j),t) ∧
  (data t).invalid = false

theorem requested {p h j t} (ok : request p h = some (j,t)) : Requested p h j t := by
  unfold request at ok
  obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨_,clean,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨IteratorTrace.dispatch_iff.mp ran,IteratorTrace.false_of_guard clean⟩
  · cases rest

def drain (p : Handle) (original : ObjectId) : Nat → Memory → Option Memory
  | 0,_ => none
  | n+1,h => do
    let (j,t) ← request p h
    let .primitive (.flag done) ← Indexed.read t j doneKey | none
    if done then return t
    let v ← Indexed.read t j valueKey
    guard (access t original Shift.shiftKey (.object shiftFn))
    let (w,u) ← Shift.shift t original
    guard (Identity.same w v)
    drain p original n u

inductive Loop (p : Handle) (a : ObjectId) : Memory → Memory → Prop where
  | stop : Requested p h j t → Read t j doneKey (.primitive (.flag true)) → Loop p a h t
  | more : Requested p h j t → Read t j doneKey (.primitive (.flag false)) →
      Read t j valueKey v → Read t a Shift.shiftKey (.object shiftFn) →
      Shift.Shifted t a v u → Loop p a u z → Loop p a h z

theorem drained {p a fuel h z} (ok : drain p a fuel h = some z) : Loop p a h z := by
  induction fuel generalizing h with
  | zero => cases ok
  | succ fuel ih =>
    rw [drain] at ok
    obtain ⟨⟨_,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨d,got,rest⟩ := Assign.bind_some_iff.mp rest
    cases d with
    | primitive x =>
      cases x with
      | flag done =>
        cases done with
        | true =>
          cases rest
          exact .stop (requested ran) (Indexed.get_data got)
        | false =>
          obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp rest
          obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
          obtain ⟨⟨_,_⟩,shift,rest⟩ := Assign.bind_some_iff.mp rest
          obtain ⟨_,same,tail⟩ := Assign.bind_some_iff.mp rest
          cases (Identity.same_iff _ _).mp (guarded same)
          exact .more (requested ran) (Indexed.get_data got) (Indexed.get_data hit)
            (read (guarded method)) (Shift.shifted shift) (ih tail)
      | _ => cases rest
    | _ => cases rest

end JsProof.Test262.IteratorHTMLDDAFilter
