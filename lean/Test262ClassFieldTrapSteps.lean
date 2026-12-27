import Test262ClassFieldTrapRoute

/-!
An affirmative internal definition exposes all three logging effects,
the handler's descriptor reads, a real definition on the target, and
validation against that updated target. A thrown harness error stops
before validation and before any later initializer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

open Objects.Properties (Fields)
open Objects.Integrity.Proxy (define finishDefine honorsDefine)

variable {r : Route} {h t : World} {body : Log} {k : Key} {v e : V}

def Forwarded (r : Route) (body : Log) (h : World) (k : Key) (v : V) (t : World) :=
  ∃ desc u o, Ready r h ∧
    IntrinsicOwn.Fresh h u ObjectBox.Brand.ordinary.prototype desc (.fresh v) ∧
    Logged body u ⟨r.target,k,desc⟩ (.full (.fresh v)) true t ∧
    t.node r.target = some o ∧ o.own k = some (.fresh v) ∧
    honorsDefine o k (.full (.fresh v)) = true

theorem forwarded (different : r.target ≠ r.receiver)
    (done : define (r.hooks (some body)) h r.receiver k (.full (.fresh v)) =
      some (.normal true,t)) :
    Forwarded r body h k v t := by
  letI dec : Decidable (Ready r h) := by unfold Ready; infer_instance
  by_cases ready : Ready r h
  · rw [route different ready,invoked] at done
    let desc := attributes h (.full (.fresh v))
    let a : Args := ⟨r.target,k,desc.1⟩
    change finishDefine r.target k (.full (.fresh v))
      ((body.run desc.2 a (.full (.fresh v))).getD (.typeError,desc.2)) = _ at done
    cases observed : body.run desc.2 a (.full (.fresh v)) with
    | none => rw [observed] at done; cases done
    | some pair =>
      obtain ⟨result,u⟩ := pair
      rw [observed] at done
      cases result with
      | typeError | throwValue => cases done
      | normal ok =>
        cases ok with
        | false => cases done
        | true =>
          have logged := log_iff.mp observed
          obtain ⟨_,_,_,_,_,replayed⟩ := logged
          obtain ⟨o,node,own⟩ := replayed.updates
          change (u.node r.target >>= fun obj =>
            Proxies.checked (honorsDefine obj k (.full (.fresh v))) u true) = _ at done
          rw [node] at done
          change Proxies.checked (honorsDefine o k (.full (.fresh v))) u true = _ at done
          rw [Proxies.checked] at done
          split at done
          · rename_i valid
            cases done
            exact ⟨_,_,o,ready,fresh,log_iff.mp observed,node,own,valid⟩
          · cases done
  · rw [unavailable different ready] at done
    cases done

inductive Delivered (r : Route) (body : Log) : World → List (Pending Initializer) → World → Prop where
  | nil {h : World} : Delivered r body h [] h
  | cons {h t u w : World} {x : Pending Initializer} {xs : List (Pending Initializer)} {v : V} :
      init h r.receiver x.init = some (.normal v,t) → Forwarded r body t x.name v u →
      Delivered r body u xs w → Delivered r body h (x::xs) w

theorem delivered {xs} (different : r.target ≠ r.receiver)
    (ok : FilledVia (r.hooks (some body)) init r.receiver h xs t) :
    Delivered r body h xs t := by
  induction ok with
  | nil => exact .nil
  | cons first sent _ ih => exact .cons first (forwarded different sent) ih

def Thrown (r : Route) (h : World) (k : Key) (v e : V) (t : World) :=
  ∃ desc u, Ready r h ∧
    IntrinsicOwn.Fresh h u ObjectBox.Brand.ordinary.prototype desc (.fresh v) ∧
    CompoundAccess.raiseError .harness u = some (.throwValue e,t) ∧
    r.call none h r.fn r.handler r.target k (.full (.fresh v)) = (.throwValue e,t)

theorem thrown (different : r.target ≠ r.receiver) (ready : Ready r h)
    (failed : CompoundAccess.raiseError .harness (attributes h (.full (.fresh v))).2 =
      some (.throwValue e,t)) :
    Thrown r h k v e t ∧
    ClassDefinition.routed (r.hooks none) h r.receiver k v = some (.throwValue e,t) := by
  have called : r.call none h r.fn r.handler r.target k (.full (.fresh v)) = (.throwValue e,t) := by
    rw [invoked,invoke,failed]
    rfl
  refine ⟨⟨_,_,ready,fresh,failed,called⟩,?_⟩
  rw [ClassDefinition.routed,route different ready,called]
  rfl
end JsProof.Test262.ClassFieldTrap
