import Test262PromiseDictionaryPropertiesRead
import Test262PromiseDictionaryCheck
import Test262ClassProbe
import Test262GeneratorMetaProbe

/-!
Reuse the property helper's exact integral Number trial and the ordinary visible-own-data probe. The mutation is not isolated per assertion. Restore the original value after the write trial, but pass the final post-deletion state on to the next check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryProperties
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes.WithProperties (trip trip_probe Probe)
open PromiseDictionary.Check (Context)

def site (h : Store) : Classes.Store := ⟨h.nodes,{}⟩

def Holder.id (ctx : Context) : Holder → Option ObjectId
  | .result => some ctx.result
  | e => do
    let name := match e with
      | .fulfilled => "fulfilledEntry"
      | .rejected => "rejectedEntry"
      | .result => "result"
    let .object i ← GeneratorMeta.resolve name ctx.env | none
    return i

def replacement : V → Option V
  | .primitive (.big _) => none
  | v => GeneratorMeta.trialValue v

def Request.allowed (r : Request) := r.writable && r.enumerable && r.configurable

def probe (ctx : Context) (r : Request) : Option Store := do
  guard (r.allowed)
  let i ← r.owner.id ctx
  let v ← r.expected.get ctx
  let o ← ctx.heap.node i
  guard (decide (o.own (.string r.field) = some (.fresh v)))
  let x ← replacement v
  guard (decide (v ≠ x))
  let t := trip (site ctx.heap) i o (.string r.field) v x true
  return ⟨t.nodes,()⟩

structure Probed (ctx : Context) (r : Request) (h : Store) : Prop where
  attributes : r.writable = true ∧ r.enumerable = true ∧ r.configurable = true
  execution : ∃ i v x, r.owner.id ctx = some i ∧ r.expected.get ctx = some v ∧
    replacement v = some x ∧ v ≠ x ∧
      ∀ call, Probe call (site ctx.heap) i (.string r.field) v x true (site h)

theorem sound {ctx : Context} {r : Request} {h : Store}
    (ok : probe ctx r = some h) : Probed ctx r h := by
  obtain ⟨_,allowed,ok⟩ := unpack ok
  obtain ⟨i,target,ok⟩ := unpack ok
  obtain ⟨v,value,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,own,ok⟩ := unpack ok
  obtain ⟨x,trial,ok⟩ := unpack ok
  obtain ⟨_,different,ok⟩ := unpack ok
  cases ok
  have flags := guarded allowed
  rw [Request.allowed,Bool.and_eq_true,Bool.and_eq_true] at flags
  have original : (site ctx.heap).node i = some o := node
  exact ⟨⟨flags.1.1,flags.1.2,flags.2⟩,i,v,x,target,value,trial,
    of_decide_eq_true (guarded different),
    fun call => trip_probe call original (of_decide_eq_true (guarded own)) x⟩

theorem Probed.gone {ctx r h} (p : Probed ctx r h) :
    ∃ i o, r.owner.id ctx = some i ∧ h.node i = some o ∧ o.own (.string r.field) = none := by
  obtain ⟨i,_,_,who,_,_,_,run⟩ := p.execution
  obtain ⟨_,_,_,o,_,_,_,_,_,_,_,_,node,removed⟩ := run (fun _ _ _ memory => (.typeError,memory))
  exact ⟨i,o,who,node,removed⟩

def run (ctx : Context) : List Request → Option Store
  | [] => some ctx.heap
  | r::rest => do run {ctx with heap:=← probe ctx r} rest

inductive Tested : Context → List Request → Store → Prop where
  | done : Tested ctx [] ctx.heap
  | step : Probed ctx r next → Tested {ctx with heap:=next} rest t → Tested ctx (r::rest) t

theorem tested {ctx rs t} (ok : run ctx rs = some t) : Tested ctx rs t := by
  induction rs generalizing ctx with
  | nil => cases ok;exact .done
  | cons r rest ih =>
    obtain ⟨next,executed,ok⟩ := unpack ok
    exact .step (sound executed) (ih ok)

end JsProof.Test262.PromiseDictionaryProperties
