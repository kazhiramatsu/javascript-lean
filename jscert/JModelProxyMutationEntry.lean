import FlowClassProxyGet
import JModelProxyMethod
import ObjectProxyMutationWrite
import ObjectProxyMutationProof
import FlowClassOrdinarySet

/-! Each mutable operation resolves its own method. In particular,
receiver-side [[GetOwnProperty]] and [[DefineOwnProperty]] need
independent routes, with no cached handler or target. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCommit
open Objects (Heap ObjectId Descriptor Key Outcome)
open Objects.Properties (Fields truthy)
open Objects.Proxies (honorsOwn honorsWrite checked)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Mutations (API)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code Select Selects Base Trap Directly Traps through through_iff)
variable {S A : Type} {h u t : Heap S} {api : API S} {i n : Nat}
  {k : Key} {v : V} {fields : Fields}

structure Methods (S : Type) where
  own : Select S
  define : Select S
  write : Select S
  erase : Select S

structure Models (m : Methods S) (api : API S) : Prop where
  own : Selects m.own (api.select .own)
  define : Selects m.define (api.select .define)
  write : Selects m.write (api.select .write)
  erase : Selects m.erase api.erase

def ordinary (api : API S) (target : ObjectId) (x : Code S A) : Code S A :=
  .read fun h => if api.links h target = .ordinary then x
    else .blocked "non-ordinary trap target"

theorem ordinary_iff {api : API S} {x : Code S A} {op : Flow.ObjectEffect.Operation S A}
    (target : ObjectId) (ok : Implements machine x op) :
    Implements machine (ordinary api target x)
      (fun h => if api.links h target = .ordinary then op h else none) := by
  intro h a t
  dsimp only
  rw [ordinary,Runs.read_iff]
  by_cases eq : api.links h target = .ordinary
  · rw [ite_eq_left eq,ite_eq_left eq]; exact ok
  · rw [ite_eq_right eq,ite_eq_right eq]; exact Implements.blocked _

theorem enter {x : Code S A} {target : ObjectId} {out : Objects.Completion A} :
    Runs machine (ordinary api target x) h out t ↔
      api.links h target = .ordinary ∧ Runs machine x h out t := by
  rw [ordinary,Runs.read_iff]
  by_cases eq : api.links h target = .ordinary
  · rw [ite_eq_left eq]
    exact ⟨fun run => ⟨eq,run⟩,fun a => a.2⟩
  · rw [ite_eq_right eq]
    exact ⟨fun bad => (by cases bad),fun bad => (eq bad.1).elim⟩

def validate (target : ObjectId) (test : Objects.Object → Bool) : Bool → Code S Bool
  | true => Flow.ProxyEffect.check target (fun o _ => test o) true
  | false => .done (.normal false)

theorem validate_iff (target test b) :
    Implements machine (W := Heap S) (validate target test b) (fun h =>
      if b then do
        let o ← h.node target
        checked (test o) h true
      else some (.normal false,h)) := by
  cases b
  · exact Implements.done _
  · exact Flow.ProxyEffect.check_iff target (fun o _ => test o) true

end JsProof.JSCert.Registered.ProxyCommit
