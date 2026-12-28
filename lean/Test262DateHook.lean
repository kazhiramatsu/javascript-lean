import Test262DateNumeric
import Test262DateBrandPrepare
import ObjectExoticPrimitive

/-!
The numeric conversion must miss @@toPrimitive and call the actual
valueOf closure with its own receiver and no arguments. The projection
of the nested date write onto ordinary objects increments the counter.
The slot effect is checked separately in the full world.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateHook
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table Ready)
open DateRealm (Holds)
open DateBrand (closure argument)
open Conversion (Operations)
open IntrinsicOwn (Reads)

variable {r : Table} {w t : World Nat} {i j f : ObjectId} {e : Epoch}

def Clean (r : Table) (w : World Nat) :=
  ∃ o, w.heap.node r.realm.objectProto = some o ∧
    o.own (.symbol 0) = none ∧ o.prototype = none

theorem Clean.keep (pre : Clean r w) (pres : w.extendsHeap t) : Clean r t := by
  obtain ⟨o,node,rest⟩ := pre
  exact ⟨o,(pres.2 _ _ node).1,rest⟩

structure Hook (r : Table) (w : World Nat) (j f : ObjectId) : Prop where
  clean : Clean r w
  node : w.heap.node j = some (argument r.realm f)
  fn : w.heap.node f = some (closure r.realm)

theorem prepare (pre : Ready r w) (clean : Clean r w) (obj : Holds r.realm w i e) :
    ∃ j f t, DateBrand.Prepared r.realm w true [.object j] t ∧
      Hook r t j f ∧ w.extendsHeap t ∧ Ready r t ∧ Holds r.realm t i e := by
  let f := w.heap.nodes.length
  let u := w.push (closure r.realm) none
  obtain ⟨_,fn,_,a⟩ := World.pushed w (closure r.realm) none
  obtain ⟨_,node,_,b⟩ := World.pushed u (argument r.realm f) none
  have kept := World.append a b
  obtain ⟨date,slot⟩ := kept.2 _ _ obj.node
  exact ⟨_,_,_,.valueOf f u rfl rfl,⟨clean.keep kept,node,(b.2 _ _ fn).1⟩,kept,
    pre.preserved kept,⟨date,slot.trans obj.slot,obj.valid⟩⟩

def increment (h : Heap Nat) : Heap Nat := {h with extra := h.extra+1}
def bump (w : World Nat) : World Nat := {w with heap := increment w.heap}

def inert : Objects.Calls Nat := fun _ _ _ h => (.typeError,h)

def ops (j f : ObjectId) (answer : Int) : Operations Nat where
  get h i k := get inert h i k (.object i) 2
  callable _ v := decide (v = .object f)
  call h v self vs :=
    if v = .object f ∧ self = .object j ∧ vs = [] then
      some (.normal (Epoch.finite answer).value,increment h)
    else none

def Primitive (w : World Nat) (j f : ObjectId) (answer : Int) (t : World Nat) :=
  Conversion.Exotic.run (ops j f answer) 0 w.heap (some .number) (.object j) =
    some (.normal (Epoch.finite answer).value,t.heap)

theorem primitive (h : Hook r w j f) (answer : Int) (same : t.heap = increment w.heap) :
    Primitive w j f answer t := by
  obtain ⟨p,node,missing,parent⟩ := h.clean
  have no : Get inert w.heap j (.symbol 0) (.object j) 2 (.normal .undef,w.heap) :=
    ⟨_,Search.parent h.node rfl rfl (Search.missing node missing parent),.absent⟩
  have own : Get inert w.heap j Conversion.valueOfKey (.object j) 2 (.normal (.object f),w.heap) :=
    ⟨_,Search.own h.node (Object.own_put _ _ _),.data⟩
  unfold Primitive
  rw [same]
  apply Conversion.Exotic.run_iff.mpr
  refine Conversion.Exotic.FromObject.fallback (method := .undef) (t := w.heap) (get_iff.mp no) rfl ?_
  apply Conversion.Ordinary.immediate
  refine Conversion.Attempts.called (t := w.heap) (v := .object f)
    (out := (.normal (Epoch.finite answer).value,increment w.heap)) (get_iff.mp own) ?_ ?_
  · exact decide_eq_true rfl
  · unfold ops
    dsimp only
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩]

end JsProof.Test262.DateHook
