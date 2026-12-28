import Test262IteratorPlanCalls

/-!
Direct capture runs at method invocation, including for suspended
helpers. The first step of a lazy helper runs only at the subsequent
next(). A source needing the value callback is outside this profile.
For a normal completion the source discards the method result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorPlan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration (Record Demand)

abbrev End := Outcome Registers Unit

def terminal (a : Apply) : Objects.Completion (Option V) → Option (Objects.Completion Unit)
  | .normal (some _) => none
  | .normal none => some (if a.seedless then .typeError else .normal ())
  | .typeError => some .typeError
  | .throwValue e => some (.throwValue e)

theorem item_deferred (a : Apply) (v : V) : terminal a (.normal (some v)) = none := rfl

theorem empty_reduce (f : Callback) :
    terminal ⟨.reduce,.callable f none⟩ (.normal none) = some .typeError := rfl

def consume (a : Apply) (h : Memory) (r : Record) : Option End := do
  let (c,t) ← Iteration.select hooks r h a.demand
  let v ← terminal a c
  return (v,t)

def Consumed (a : Apply) (h : Memory) (r : Record) (out : End) :=
  ∃ c, Iteration.Selected hooks r h a.demand (c,out.2) ∧ terminal a c = some out.1

theorem consume_iff {a h r out} : consume a h r = some out ↔ Consumed a h r out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,got,tail⟩ := unpack ok
    obtain ⟨v,taken,eq⟩ := unpack tail
    cases eq
    exact ⟨c,Iteration.select_iff.mp got,taken⟩
  · rintro ⟨c,got,taken⟩
    exact repack (Iteration.select_iff.mpr got) (repack taken rfl)

def decideAt (a : Apply) (resume : Bool) : Outcome Registers Record → Option End
  | (.throwValue err,h) => if resume then none else some (.throwValue err,h)
  | (.typeError,h) => if resume then none else some (.typeError,h)
  | (.normal r,h) =>
    if resume = a.method.suspends then consume a h r
    else if resume then none else some (.normal (),h)

inductive At (a : Apply) : Bool → Outcome Registers Record → End → Prop where
  | captureThrow : At a false (.throwValue e,h) (.throwValue e,h)
  | captureType : At a false (.typeError,h) (.typeError,h)
  | suspended (lazyMethod : a.method.suspends = true) :
      At a false (.normal r,h) (.normal (),h)
  | step (whenCalled : resume = a.method.suspends) (taken : Consumed a h r out) :
      At a resume (.normal r,h) out

theorem at_iff {a resume record out} :
    decideAt a resume record = some out ↔ At a resume record out := by
  constructor
  · obtain ⟨c,h⟩ := record
    cases c with
    | throwValue =>
      cases resume <;> intro ok <;> cases ok
      exact .captureThrow
    | typeError =>
      cases resume <;> intro ok <;> cases ok
      exact .captureType
    | normal r =>
      rw [decideAt]
      split
      next eq => exact fun ok => .step eq (consume_iff.mp ok)
      next ne =>
        cases resume
        · intro ok
          cases ok
          exact .suspended (by cases susp : a.method.suspends
                               · exact False.elim (ne susp.symm)
                               · rfl)
        · intro bad
          cases bad
  · intro ok
    cases ok with
    | captureThrow => rfl
    | captureType => rfl
    | suspended lazyMethod => rw [decideAt,lazyMethod]; rfl
    | step eq taken => rw [decideAt,ite_eq_left eq]; exact consume_iff.mpr taken

def operate (a : Apply) (resume : Bool) (h : Memory) (id : ObjectId) : Option End := do
  let got ← Iteration.direct hooks h id
  decideAt a resume got

def Operated (a : Apply) (resume : Bool) (h : Memory) (id : ObjectId) (out : End) :=
  ∃ got, Iteration.Captured hooks h id got ∧ At a resume got out

theorem operate_iff {a resume h id out} :
    operate a resume h id = some out ↔ Operated a resume h id out := by
  constructor
  · intro ok
    obtain ⟨_,acquired,rest⟩ := unpack ok
    exact ⟨_,Iteration.direct_iff.mp acquired,at_iff.mp rest⟩
  · rintro ⟨_,acquired,rest⟩
    exact repack (Iteration.direct_iff.mpr acquired) (at_iff.mpr rest)

theorem resumed {a h id out} (ok : Operated a true h id out) :
    a.method.suspends = true ∧
    ∃ r t, Iteration.Captured hooks h id (.normal r,t) ∧ Consumed a t r out := by
  obtain ⟨_,cap,call⟩ := ok
  cases call with
  | step eq taken => exact ⟨eq.symm,_,_,cap,taken⟩

theorem setup_error_excluded {a h id err t}
    (bad : Iteration.Captured hooks h id (.throwValue err,t)) :
    operate a true h id = none ∧ operate a false h id = some (.throwValue err,t) := by
  rw [operate,operate,Iteration.direct_iff.mpr bad]
  exact ⟨rfl,rfl⟩
end JsProof.Test262.IteratorPlan
