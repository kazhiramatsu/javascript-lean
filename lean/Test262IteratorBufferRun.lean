import Test262IteratorBufferRealm
import Test262IteratorBufferEdition

/-!
Execute every statement. A successful sequence records the inherited
method and the indexed step of every request. The same sequence runs
with the same heap and observations over every permitted byte image.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)
open TypedArrays (Fixed Element)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell)
open DataViews (Bytes zeros)
open IteratorIndexed (field observe observed move moved store)

def run (ops : Engine) (s : State) : Command → Option State
  | .next k => move ops s k
  | .check f v => observe s f v

def execute (ops : Engine) (s : State) : List Command → Option State
  | [] => some s
  | c::cs => do execute ops (← run ops s c) cs

inductive Steps (ops : Engine) : State → List Command → State → Prop where
  | stop : Steps ops s [] s
  | next {s : State} {j : ObjectId} {t : Level} {k : Bool} {cs : List Command} {z : State} :
      inherited s.active s.id = true → Indexed.Step ops s.active (j,t) →
      Steps ops (store s t k j) cs z → Steps ops s (.next k::cs) z
  | check {s : State} {j : ObjectId} {f : IteratorIndexed.Field} {v : Datum} {cs : List Command} {z : State} :
      s.result = some j → field s.active.heap j f = some (.primitive v) →
      Steps ops s cs z → Steps ops s (.check f v::cs) z

variable {ops other : Engine} {s z : State} {cs : List Command}

theorem steps_iff : execute ops s cs = some z ↔ Steps ops s cs z := by
  constructor
  · intro ok
    induction cs generalizing s with
    | nil => cases ok;exact .stop
    | cons c cs ih =>
      obtain ⟨_,one,rest⟩ := unpack ok
      cases c with
      | next =>
        obtain ⟨_,_,asked,step,rfl⟩ := moved one
        obtain ⟨_,found,_⟩ := unpack asked
        exact .next (guarded found) step (ih rest)
      | check =>
        obtain ⟨rfl,_,id,seen⟩ := observed one
        exact .check id seen (ih rest)
  · intro ok
    induction ok with
    | stop => rfl
    | @next s j t k cs z yes step _ ih =>
      have allowed : accepts s.id (.object s.id) = true := IteratorObjects.accepts_iff.mpr rfl
      have success : request ops s s.id = some (.normal j,t) := by
        rw [request,yes,allowed,Indexed.step_iff.mpr step]
        rfl
      exact repack (x := store s t k j) (repack success rfl) ih
    | @check s j f v cs z id seen _ ih =>
      have success : observe s f v = some s := by
        rw [observe,id]
        dsimp only [Bind.bind,Option.bind]
        rw [decide_eq_true seen]
        rfl
      exact repack success ih

theorem Steps.transfer (ok : Steps ops s cs z) (refineOps : Indexed.Refines ops other) :
    Steps other s cs z := by
  induction ok with
  | stop => exact .stop
  | next seen step _ ih => exact .next seen (step.transfer refineOps) ih
  | check id seen _ ih => exact .check id seen ih

theorem Steps.typedNext {a little bytes k}
    (ok : Steps (physical a little bytes) s (.next k::cs) z) :
    ∃ j t, delayed a little bytes s.active = some (j,t) ∧
      Steps (physical a little bytes) (store s t k j) cs z := by
  cases ok with
  | next _ step rest =>
    rw [agrees]
    exact ⟨_,_,Indexed.step_iff.mpr step,rest⟩
end JsProof.Test262.IteratorBuffer
