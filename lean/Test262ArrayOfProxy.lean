import Test262ArrayOfConstruct
import ObjectIntegrityProxy

/-!
ECMA-262 (2025) §10.5.6. The successful handler lookup precedes
FromPropertyDescriptor and a throwing trap. The thrown object and
post-call heap are retained. No invariant check runs after an abrupt trap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open IteratorBuild.Read (small expected equal instanceOf)
open IteratorCopy.Read (endAssertion endObject define)
open Assign (lengthKey indexKey)
open ArrayOf (Site Ops End)
open Assignment.Closing (Hooks)
open IteratorBuild (plain customInstance constructor inherited)
open IteratorBuild.Id (root arrayProto customProto objectCtor arrayCtor ctor)
open Compound.ArithmeticNumber (sum)


open Properties (Fields)

def looked (h : Memory) (handler : ObjectId) : Bool :=
  decide (Indexed.read h handler (key "defineProperty") = some (.object trapId))

def base (p : Handler) : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i = p.proxy then .live p.target p.handler else .ordinary
    lookup := fun h handler op =>
      if op = .define ∧ looked h handler then (.normal (some trapId),h)
      else (.typeError,h)}

def afterDescriptor (h : Memory) (d : Fields) :=
  (h.allocate (IntrinsicOwn.materialize root d.complete)).2

def trap (k : Nat) (p : Handler) : Integrity.Proxy.Hooks State where
  base := base p
  prevent h _ _ _ := (.typeError,h)
  extensible h _ _ _ := (.typeError,h)
  define h f obj target name d :=
    if f = trapId ∧ obj = p.handler ∧ target = p.target ∧ name = indexKey k then
      thrown (.index k) (afterDescriptor h d)
    else (.typeError,h)

def proxyDefine (h : Memory) (i k : Nat) (x : V) : Option (Outcome State Unit) := do
  let p ← h.extra.proxy
  guard (decide (i = p.proxy ∧ p.target ≠ p.proxy) && looked h p.handler)
  return thrown (.index k) (afterDescriptor h (.full (.fresh x)))

variable {p : Handler} {h t : Memory} {i k : Nat} {v e : V}

theorem trap_raised (apart : p.target ≠ p.proxy) (chosen : looked h p.handler = true)
    (d : Fields) :
    Integrity.Proxy.define (trap k p) h p.proxy (indexKey k) d =
      some (thrown (.index k) (afterDescriptor h d)) := by
  have live : (trap k p).base.link h p.proxy = .live p.target p.handler := ite_eq_left rfl
  have direct : (trap k p).base.link h p.target = .ordinary := ite_eq_right apart
  have found : (trap k p).base.lookup h p.handler .define = (.normal (some trapId),h) :=
    ite_eq_left ⟨rfl,chosen⟩
  rw [Integrity.Proxy.define,Proxies.trapped_after_lookup live direct found]
  dsimp only [trap]
  rw [ite_eq_left ⟨rfl,rfl,rfl,rfl⟩]
  rfl

theorem trap_effects (ok : proxyDefine h i k v = some (.throwValue e,t)) :
    ∃ p desc u, h.extra.proxy = some p ∧ i = p.proxy ∧
      (∀ call, Get call h p.handler (key "defineProperty") (.object p.handler) h.nodes.length
        (.normal (.object trapId),h)) ∧
      IntrinsicOwn.fromDescriptor h root (some (.fresh v)) = (.normal (.object desc),u) ∧
      h.node desc = none ∧ thrown (.index k) u = ((Objects.Completion.throwValue e : Objects.Completion Unit),t) ∧
      Integrity.Proxy.define (trap k p) h i (indexKey k) (.full (.fresh v)) =
        some (.throwValue e,t) := by
  obtain ⟨p,selected,rest⟩ := unpack ok
  obtain ⟨_,guarded',done⟩ := unpack rest
  obtain ⟨live,found⟩ := Bool.and_eq_true_iff.mp (guarded guarded')
  obtain ⟨eq,apart⟩ := of_decide_eq_true live
  cases eq
  cases done
  refine ⟨p,_,_,selected,rfl,Indexed.get_data (of_decide_eq_true found),rfl,
    h.allocate_fresh (IntrinsicOwn.materialize root (.fresh v)),rfl,?_⟩
  exact trap_raised apart found (.full (.fresh v))
end JsProof.Test262.ArrayOf
