import Test262TemporalEraValidationConsequence

/-!
Use the calling realm's constructor and read its prototype in
the resulting heap. OrdinaryHasInstance must find that prototype
at the first hop without needing to invoke any accessor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request
open TemporalTypes (Global Caught)
open TemporalMonthBound (LiteralObject literal)
open TemporalMonthCap (Allocated Dense allocate)
open TemporalLunarDelta (Preserves)

variable {g : Scenario} {a : Row} {p : Program} {f : Fault}
variable {q : Request} {v : Payload} {yes : Bool}
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i j n : Nat}

def Live (r : Realm) (e : TypeErrorInfo) (g : Scenario) (w : World S) :=
  Global r e (site g) w ∧ r.calls r.ctor = true

theorem Live.keep (live : Live r e g w) (ex : w.extendsHeap t) : Live r e g t :=
  ⟨live.1.preserved ex,live.2⟩

open TemporalInvalid.Example in
theorem possible (g : Scenario) : ∃ r e, ∃ w : World Unit, Live r e g w := by
  let s := site g
  obtain ⟨_,node,_,pres⟩ := World.push_state (world s) (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state ((world s).push (box "constructor" 9) none) {} none
  refine ⟨realm,⟨8,9⟩,_,⟨(live s).preserved (World.append pres later),?_,by decide⟩,rfl⟩
  exact ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩

def ordinary (r : Realm) (call : Calls S) : HasInstance.Ops S where
  callable _ := r.calls
  target _ _ := none
  delegate _ _ _ := none
  prototype h c := Objects.get call h c (key "prototype") (.object c) 1
  walk := HasInstance.ordinaryWalk

def Tested (r : Realm) (w : World S) (g : Scenario) (i : ObjectId) :=
  IntrinsicOwn.Reads w.heap r.root (key g.family.name) (.object r.ctor) ∧
    ∀ call, HasInstance.ResultOf (ordinary r call) w.heap (.object r.ctor) (.object i)
      (.normal true,w.heap)

theorem tested (live : Live r e g w)
    (node : w.heap.node i = some {prototype := some (r.prototype g.family)}) : Tested r w g i := by
  have lookup := IntrinsicOwn.HasSlot.read live.1.site.second
  refine ⟨IntrinsicOwn.HasSlot.read live.1.site.first,?_⟩
  intro call
  apply HasInstance.run_iff.mp
  have route : HasInstance.route (ordinary r call) w.heap (.object r.ctor) (.object i) =
      .inspect r.ctor i := by
    simp only [HasInstance.route,ordinary,live.2,ite_true]
  have proto : (ordinary r call).prototype w.heap r.ctor =
      some (.normal (.object (r.prototype g.family)),w.heap) := Objects.get_iff.mp (lookup call)
  rw [HasInstance.run,route]
  dsimp only
  rw [proto]
  change HasInstance.ordinaryWalk w.heap i (r.prototype g.family) = _
  have link : Lineage.contains w.heap i (r.prototype g.family) = some true := by
    rw [Lineage.contains,node]
    have lt := Heap.node_lt node
    cases size : w.heap.nodes.length with
    | zero => rw [size] at lt; cases lt
    | succ m =>
      change Prototypes.walk _ _ (some _) (m+1) = _
      rw [Prototypes.walk,ite_eq_left rfl]
  rw [HasInstance.ordinaryWalk,link]
  rfl

end JsProof.Test262.TemporalEraValidation
