import Test262DateISOEdgeCreation

/-! Each iso call allocates a fresh Date with the shifted argument.
The returned Text comes from the checked UTC formatter. A thrown
RangeError is allocated, caught and checked through its constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateISOEdge
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open IntrinsicOwn (HasSlot)
set_option exponentiation.threshold 4096

structure Example where
  delta : Int
  expected : ISO.Result
  deriving Lean.ToExpr

def checkOne (n : Int) (x : Example) :=
  exactSum n x.delta && decide (x.expected ≠ .typeError) &&
    decide (ISO.render (Epoch.clip (n+x.delta)) = some x.expected)

inductive Acknowledged (w : World Unit) : ISO.Result → World Unit → Prop where
  | returned : Acknowledged w (.normal text) w
  | raised : DateRealm.Caught range w t → Acknowledged w .rangeError t

structure Visit (n : Int) (x : Example) (w t : World Unit) : Prop where
  shifted : ExactSum n x.delta
  constructor : Construct (.millis (n+x.delta)) (Epoch.clip (n+x.delta))
  body : ∃ i u, DateRealm.Created table.realm w (Epoch.clip (n+x.delta)) i u ∧
    Resolved u i ∧ ISO.Steps u (.object i) x.expected ∧
    ISO.run u (.object i) = some x.expected ∧ Acknowledged u x.expected t
  preserved : w.extendsHeap t

section
variable {w : World Unit} {n : Int} {x : Example}

theorem acknowledge (h : Ready w) (out : ISO.Result) (ok : out ≠ .typeError) :
    ∃ t, Acknowledged w out t ∧ w.extendsHeap t := by
  cases out with
  | typeError => exact False.elim (ok rfl)
  | rangeError =>
    obtain ⟨t,caught,kept⟩ := DateRealm.caught h.exception
    exact ⟨t,.raised caught,kept⟩
  | normal => exact ⟨_,.returned,⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩⟩

theorem visit (h : Ready w) (ok : checkOne n x = true) :
    ∃ t, Visit n x w t ∧ Ready t := by
  rw [checkOne,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have sum := exact_sum ok.1.1
  have exactArgs := ok.1.1
  rw [exactSum,Bool.and_eq_true] at exactArgs
  have start : (Dates.Input.millis (n+x.delta)).eval = some (Epoch.clip (n+x.delta)) := by
    rw [Dates.Input.eval,ite_eq_left exactArgs.2]
  obtain ⟨i,u,c,b,_⟩ := DateTable.start h.date start
  have active := h.keep b.extendsOld
  have out := (ISO.present b.holds.slot).trans ok.2
  obtain ⟨t,seen,kept⟩ := acknowledge active x.expected ok.1.2
  exact ⟨t,⟨sum,c,⟨i,u,b,resolved active b.holds,ISO.sound out,out,seen⟩,
    World.append b.extendsOld kept⟩,active.keep kept⟩

end

def each (n : Int) : List Example → Bool
  | [] => true
  | x::xs => checkOne n x && each n xs

inductive Checks (n : Int) : World Unit → List Example → World Unit → Prop where
  | done : Checks n w [] w
  | next : Visit n x w t → Checks n t xs u → Checks n w (x::xs) u

theorem checked {n : Int} {w : World Unit} {xs : List Example} (h : Ready w) (ok : each n xs = true) :
    ∃ t, Checks n w xs t ∧ w.extendsHeap t ∧ Ready t := by
  induction xs generalizing w with
  | nil => exact ⟨w,.done,⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩,h⟩
  | cons x xs ih =>
    rw [each,Bool.and_eq_true] at ok
    obtain ⟨u,entry,active⟩ := visit h ok.1
    obtain ⟨t,rest,kept,post⟩ := ih active ok.2
    exact ⟨t,.next entry rest,World.append entry.preserved kept,post⟩

end JsProof.Test262.DateISOEdge
