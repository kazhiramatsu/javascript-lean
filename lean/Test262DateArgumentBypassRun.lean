import Test262DateArgumentSlots

/-!
Three calls in one world. The Date function ignores the evaluated
argument. Copy construction reads the slot, even with a throwing own
accessor. Constructing from the other object finally triggers Get.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.DateArgumentBypass
open Objects Objects.Dates DateJSONCall
open DateArgument (target Execute)
open DateJSONRealm (realm)
open DateHintRealm (symbol)

structure Program where
  wantsTest : Bool
  deriving Lean.ToExpr

def throwing (h : H) (f i : ObjectId) :=
  ((push h f (.object i) []).allocate (message [])).2

def after (n : Int) := throwing (copy n).heap 25 22

structure Copied (n : Int) : Prop where
  slot : (poisonedBoth n).slot (.object 23) = some (23,.finite n)
  wouldThrow : Get getter (poisonedBoth n).heap 23 (.symbol symbol) (.object 23) 4
    (.throwValue (.object 28),throwing (poisonedBoth n).heap 27 23)
  skipped : ∀ ops, Argument.Steps ops symbol (poisonedBoth n) (.object 23)
    (.normal (.finite n),(poisonedBoth n).heap)
  made : DateRealm.Created realm (poisonedBoth n) (.finite n) 28 (copy n)
  original : (copy n).internal 23 = some (.finite n)
  quiet : (copy n).heap.extra.events = []

theorem copied {n : Int} (valid : (Epoch.finite n).Valid) : Copied n := by
  have slot : (poisonedBoth n).slot (.object 23) = some (23,.finite n) := rfl
  refine ⟨slot,get_iff.mpr rfl,?_,fresh valid rfl rfl,rfl,rfl⟩
  intro ops
  have clipped : Argument.normalize (.finite n) = .finite n := ite_eq_left valid
  have ran := Argument.Steps.bypass (ops := ops) (symbol := symbol) slot
  rw [clipped] at ran
  exact ran

structure Raised (n : Int) : Prop where
  access : Get getter (copy n).heap 22 (.symbol symbol) target 4
    (.throwValue (.object 29),after n)
  ran : Execute (copy n) (.throwValue (.object 29),after n)
  once : (after n).extra.events = [⟨25,target,[]⟩]
  freshError : (copy n).heap.node 29 = none
  placed : (after n).node 29 = some (message [])

theorem raised (n : Int) : Raised n :=
  ⟨get_iff.mpr rfl,Argument.run_iff.mp rfl,rfl,rfl,rfl⟩

def check (p : Program) :=
  (observe p.wantsTest (.throwValue (.object 29)) (after 0)).isSome

def Verified (p : Program) :=
  ∀ (n : Int), (Epoch.finite n).Valid → ∀ display now,
    Prepared n ∧
    CallNow.Steps display now (poisonedBoth n) [target]
      (.normal (.primitive (.text (display now))),poisonedBoth n) ∧
    Copied n ∧ Raised n ∧
    ∃ h, Caught p.wantsTest (.throwValue (.object 29)) (after n) h

theorem heap_independent (n : Int) : after n = after 0 := rfl

theorem verified {p} (ok : check p = true) : Verified p := by
  intro n valid display now
  refine ⟨preparedBoth valid,CallNow.executed ..,copied valid,raised n,?_⟩
  rw [heap_independent]
  unfold check at ok
  generalize seen : observe _ _ _ = answer at ok
  cases answer with
  | none => cases ok
  | some h => exact ⟨h,caught seen⟩

end JsProof.Test262.DateArgumentBypass
