import Test262IteratorGuestHelperSelect

/-! The method donor is not the target of either call. A borrowed
return on a suspended-start helper closes its own local source.
The next loop observes a yielded value, the return loop the method
realm's completed result. No result prototype is inspected. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuestHelper
open Objects
open GeneratorMeta (key guarded)
open IteratorTrace (Memory)
open IteratorRealms (Side)
open IteratorForeign (Read access read via callId)
open IteratorClosure (on closedKey)
open IteratorGuest (Row Bound enter entered Enter observe observed Observed hooks)
open Iteration.Helper (Request)

structure Program where
  classInfo : Class
  rows : List Row
  next : IteratorFrom.ObjectResult
  before : Bool
  finish : IteratorFrom.ObjectResult
  after : Bool
  deriving Repr, Lean.ToExpr

def Program.goal (p : Program) : Request → IteratorFrom.ObjectResult
  | .next => p.next
  | .leave => p.finish

def resultSide : Request → Side
  | .next => .main
  | .leave => .guest

def flag (h : Memory) (i : ObjectId) (want : Bool) : Request → Bool
  | .next => true
  | .leave => access h i closedKey (on want)

def Flag (h : Memory) (i : ObjectId) (want : Bool) : Request → Prop
  | .next => True
  | .leave => Read h i closedKey (on want)

theorem flag_read {h i want q} (ok : flag h i want q = true) : Flag h i want q := by
  cases q with
  | next => trivial
  | leave => exact read ok

def trial (p : Program) (q : Request) (b : Bound) (h : Memory) : Option Memory := do
  let t ← extract h b q
  let (i,u) ← IteratorLazy.create t cls (some p.classInfo.closing.field)
  let baseOps := base p.classInfo i
  let (j,v) ← enter baseOps .main .direct b u i
  guard (flag v i p.before q)
  guard (via v guest (fn q))
  let w ← observe (resultSide q) (hooks baseOps b) v j q (p.goal q)
  guard (flag w i p.after q)
  return w

def Tried (p : Program) (q : Request) (b : Bound) (h w : Memory) :=
  ∃ t i u j v, Extracted h b q t ∧
    IteratorLazy.Created t cls (some p.classInfo.closing.field) i u ∧
    Enter (base p.classInfo i) .main .direct b u i j v ∧
    Flag v i p.before q ∧ Read v (fn q) (key "call") (.object (callId guest)) ∧
    Observed (resultSide q) (hooks (base p.classInfo i) b) v j q (p.goal q) w ∧
    Flag w i p.after q

theorem tried {p q b h w} (ok : trial p q b h = some w) : Tried p q b h w := by
  obtain ⟨t,donor,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,u⟩,source,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨j,v⟩,localMade,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,before,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,method,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨z,ran,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,after,eq⟩ := Assign.bind_some_iff.mp more
  cases eq
  exact ⟨t,i,u,j,v,extracted donor,IteratorLazy.created source,entered localMade,
    flag_read (guarded before),read (guarded method),observed ran,flag_read (guarded after)⟩

end JsProof.Test262.IteratorGuestHelper
