import Test262UsingAbortedInput

/-!
For a classical loop the binding failure is processed before the first condition, body or update. Both sites route the one-item list through the same cleanup before assert.throws or its async counterpart can observe the pending Error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAborted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingThrow (Observed Work allocate)
open UsingOrder (Created begin Succeeded success)

inductive Site : Bool → Option Nat → Prop where
  | callback : Site false none
  | beforeTest : Site true (some 0)

def counter (p : Program) : Option Nat := if p.loop then some 0 else none


/-- Model the abrupt/normal split in ForStatement's lexical initialization.
    On failure even a continuation that would throw or never complete is
    unreachable. Release goes directly to the lexical cleanup cursor. -/
def afterBinding (counter : Option Nat) (next : Option Nat → V → Work → Option Work)
    (w : Work) : Option Work :=
  match w.prior with
  | .ok value => next counter value w
  | .error _ => some w

theorem before_body {p f w} (ready : Prepared p f w) (next : Option Nat → V → Work → Option Work) :
    afterBinding (counter p) next w = some w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,prior⟩ := ready
  rw [afterBinding,prior]

def run (p : Program) : Option Frame := do
  let f ← begin p.async p.preparation
  let h ← UsingThrow.trial p.async 40 (prepare p) f
  ResourceEffect.run p.access.after {f with heap:=h}

def Executed (p : Program) (u : Frame) : Prop :=
  ∃ f w h, Created p.async p.preparation f ∧ Site p.loop (counter p) ∧
    Prepared p (allocate p.async f) w ∧
    (∀ next, afterBinding (counter p) next w = some w) ∧ Observed p.async 40 f w h ∧
    ResourceEffect.Trace p.access.after {f with heap:=h} u

theorem executed {p u} (ok : run p = some u) : Executed p u := by
  obtain ⟨f,started,rest⟩ := unpack ok
  obtain ⟨h,called,last⟩ := unpack rest
  obtain ⟨w,set,seen⟩ := UsingThrow.observed called
  refine ⟨f,w,h,UsingOrder.created started,?_,prepared set,before_body (prepared set),seen,ResourceEffect.executed last⟩
  unfold counter
  cases p.loop
  · exact .callback
  · exact .beforeTest

def verify (helpers : Bool) (p : Program) : Bool :=
  decide (helpers = p.async) && (run p).any (fun u => success p.async u.heap)

def Passed (helpers : Bool) (p : Program) : Prop :=
  helpers = p.async ∧ ∃ u, Executed p u ∧ Succeeded p.async u.heap

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨same,check⟩ := ok
  cases r : run p with
  | none => rw [r] at check; cases check
  | some h =>
    rw [r] at check
    exact ⟨same,h,executed r,UsingOrder.succeeded check⟩
end JsProof.Test262.UsingAborted
