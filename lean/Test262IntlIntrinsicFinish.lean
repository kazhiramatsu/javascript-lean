import Test262IntlIntrinsicDispatch

/-!
Drive allocation and the actual option reads to a normal continuation. The tainted-name programs assert only normal completion, so their final values are quantified, and successive Date calls thread their projected heaps. Data-dependent assertions are carried separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIntrinsic
open Values Objects


open Intl.Intrinsic
open IntlConstruction (ctor proto)
open IntlRangeErrors (Setup)
open Objects.Intl

def options (box : Assign.Ops Unit) (k : Route) (reply : V) : Resolve.Continue Unit V :=
  fun _ _ value h => do
    let t ← (Options.Site.mk k.service false).prepare box h value
    let (.normal i) := t.result | none
    Options.inspect k.service call i (fun u => some (.normal reply,u))
      (Options.keys k.service) t.heap

def issue (box : Assign.Ops Unit) (k : Route) (p : Bool) (h : Memory) (reply : V) :=
  Resolve.construct k.service (IntlConstruction.ops h) (fun _ => proto) ctor Setup.indexOps
    (k.locales p) .undef h (options box k reply)

def Returns (k : Route) (p : Bool) (h : Memory) :=
  ∀ box reply, issue box k p h reply = some (.normal reply,after k p h)

theorem finishes {k p h} (a : Entered k p h) : Returns k p h := by
  intro box reply
  rw [issue,a.enter]
  unfold options
  rw [a.clean.prepares]
  exact EmptyOptions.isolated (Intrinsic.optional k) _ _ _ _

structure Called (k : Route) (p : Bool) (h : Memory) : Prop where
  entered : Entered k p h
  returned : Returns k p h
  retained : Live k p (after k p h)

theorem called {k p h} (a : Live k p h) : Called k p h :=
  ⟨entered a,finishes (entered a),(entered a).retains⟩

def CompletedCalls (k : Route) (p : Bool) :=
  match k with
  | .date =>
    ∀ a : Clock, let h := (ticks (frame .date p) a).heap
    Called .date p h ∧
      (p = false → ∀ b c : Clock,
        let u := (ticks (after .date p h) b).heap
        let v := (ticks (after .date p u) c).heap
        Called .date p u ∧ Called .date p v)
  | _ => Called k p (frame k p)

theorem completedCalls (k : Route) (p : Bool) : CompletedCalls k p := by
  cases k with
  | big | text | number => exact called (live _ _)
  | date =>
    intro a
    have first := (dated (live .date p) a .all).prepared
    refine ⟨called first.origin,?_⟩
    intro _ b c
    have second := (dated first.retains b .date).prepared
    have third := (dated second.retains c .time).prepared
    exact ⟨called second.origin,called third.origin⟩

end JsProof.Test262.IntlIntrinsic
