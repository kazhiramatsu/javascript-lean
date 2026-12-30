import Test262IntlDateZonedRead
import ObjectIntlDateZonedDirect
import ObjectIntlDateZonedLocale
import ObjectIntlBound

/-!
A fresh DateTimeFormat has a brand for the direct methods. For format the accessor first captures the receiver, independently of legacy fallback support. All underlying formatting continuations are unreachable on these inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateZoned
open Values Objects



open Temporal (World)
open Intl.DateZoned (one two)
def instanceAt (s : Intl.Bound.State) (proto : ObjectId) := Intl.Bound.create .date proto s

structure Dispatched (s : Intl.Bound.State) (proto : ObjectId) : Prop where
  fresh : s.node (instanceAt s proto).1 = none
  brand : Intl.Bound.brand (instanceAt s proto).2 (instanceAt s proto).1
    Intl.Service.dateTime.name = true
  getter : ∀ fn legacy fallback,
    let (i,h) := instanceAt s proto
    let (f,u) := Intl.Bound.remember .date fn i h
    Intl.Bound.getter .date fn legacy fallback (.object i) h = (.normal (.object f),u) ∧
    u.extra.captures f = some (.date,i)

theorem dispatched (s proto) : Dispatched s proto := by
  obtain ⟨fresh,_,slot⟩ := Intl.Bound.created .date proto s
  refine ⟨fresh,Intl.Bound.initialized slot,?_⟩
  intro fn legacy fallback
  exact ⟨Intl.Bound.first slot fn legacy fallback,(Intl.Bound.remembered ..).2.2.2.1⟩

variable {S A : Type} {s : Intl.Bound.State} {proto : ObjectId}

def runOne (parts : Bool) (s : Intl.Bound.State) (proto : ObjectId)
    (ops : Strings.Ops S) (w : World S) (v : Objects.Value)
    (k : Objects.Value → Heap S → Option (Outcome S A)) :=
  let (i,h) := instanceAt s proto
  if parts then
    Intl.enter (Intl.Bound.brand h) Intl.Service.dateTime.name (.object i) [v] w.heap
      fun _ vs t => one w.slots ops (vs.headD .undef) t k
  else one w.slots ops v w.heap k

theorem one_rejected {w : World S} {i n} (live : w.internal i = some (.zonedUTC n))
    (parts : Bool) (ops : Strings.Ops S)
    (k : Objects.Value → Heap S → Option (Outcome S A)) :
    runOne parts s proto ops w (.object i) k = some (.typeError,w.heap) := by
  cases parts
  · exact Intl.DateZoned.singleton live ops k
  · change Intl.enter (Intl.Bound.brand (instanceAt s proto).2) Intl.Service.dateTime.name
      (.object (instanceAt s proto).1) [.object i] w.heap
      (fun _ vs t => one w.slots ops (vs.headD .undef) t k) = _
    rw [Intl.accepts (dispatched s proto).brand]
    exact Intl.DateZoned.singleton live ops k

def runPair (s : Intl.Bound.State) (proto : ObjectId)
    (ops : Strings.Ops S) (w : World S) (v z : Objects.Value)
    (k : Intl.DateKind.Next S A) :=
  let (i,h) := instanceAt s proto
  Intl.DateKind.run (Intl.Bound.brand h) w.slots ops w.heap (.object i) v z (two w.slots k)

theorem pair_rejected {w : World S} {i j x y}
    (live : w.internal i = some (.zonedUTC x)) (second : w.internal j = some (.zonedUTC y))
    (ops : Strings.Ops S) (k : Intl.DateKind.Next S A) :
    runPair s proto ops w (.object i) (.object j) k = some (.typeError,w.heap) :=
  Intl.DateZoned.range (dispatched s proto).brand ops live second k

end JsProof.Test262.IntlDateZoned
