import JModelIteratorAbruptSite

/-!
Infer the trap key, the falsy result and the freshly allocated error independently of the expected constructor and field assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorValueFailure
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorProxyValue (Trap Layout layout getKey errorId customId home ops proxy)
open IteratorInputs (userNext callback)
open IteratorClosure (on realm)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (doneKey valueKey)
open Iteration (Record)
open IteratorClassFields (Plain)
variable {p : IteratorProxyValue.Program} {spec : Trap} {l : Layout}
  {r : Record} {err : ObjectId} {out : Objects.Completion V}
open IteratorApply (Read)

theorem occurrence (hit : Failure i spec r h (.object err) t) :
    r.iterator = i ∧ r.method = .object userNext ∧ valueKey = .string spec.key ∧
    doneKey ≠ .string spec.key ∧ Properties.truthy (.primitive spec.fallback) = false ∧
    ∃ u proto, Ends (result spec.done) h (layout h).result u ∧
      Ends (pick (layout h) (layout h).handler) u (.normal (some (layout h).fn)) u ∧
      Ends (read i spec (layout h) (layout h).result doneKey)
        u (.normal (.primitive spec.fallback)) u ∧
      Ends (read i spec (layout h) (layout h).result valueKey)
        u (.throwValue (.object err)) t ∧
      IteratorApply.Read (ops i spec).call u customId (key "prototype") (.object proto) ∧
      u.node err = none ∧ t.node err = some {prototype := some proto} := by
  obtain ⟨j,u,v,z,made,done,truth,value⟩ := hit
  obtain ⟨receiver,method,result⟩ := returned made
  obtain ⟨rfl,ne,_⟩ := fresh result
  obtain ⟨other,rfl,rfl⟩ := normal ne done
  obtain ⟨site,error⟩ := thrown ne value
  obtain ⟨proto,get,missing,stored⟩ := IteratorProxyValue.raised error (ops i spec).call
  exact ⟨receiver,method,site,other,truth,_,proto,result,
    (routed ne done (by intro bad; cases bad)).1,done,value,
    IteratorApply.read_iff.mpr get,missing,stored⟩

theorem done_would_throw (keyed : doneKey = .string spec.key)
    (hit : Failure i spec r h (.object err) t) : False :=
  (occurrence hit).2.2.2.1 keyed

theorem truthy_stops_early (truth : Properties.truthy (.primitive spec.fallback) = true)
    (hit : Failure i spec r h (.object err) t) : False := by
  have isFalse := (occurrence hit).2.2.2.2.1
  rw [truth] at isFalse
  cases isFalse

end JsProof.JSCert.Registered.IteratorValueFailure
