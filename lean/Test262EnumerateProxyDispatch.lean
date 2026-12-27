import Test262EnumerateProxy
import ObjectEnumerateProjection

/-!
Construction, trap identity and descriptor forwarding. Body expressions
allocate a fresh array or error but preserve the ordinary target.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateProxy
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input Atom Command World Context Trace)
variable {p : Program} {h t : World} {c : Call} {i : ObjectId} {o : Object}
  {result : Reply} {xs : List Key} {api : API} {out : Trace}

theorem Body.preserves {body : Body} (hit : h.node i = some o)
    (run : body.evaluate h = some (result,t)) : t.node i = some o := by
  cases body with
  | fail =>
    cases run
    exact Heap.allocate_preserves hit {}
  | labels values =>
    rw [Body.evaluate] at run
    obtain ⟨⟨v,next⟩,made,run⟩ := unpack run
    rw [Test262.Enumerate.Input.eval] at made
    obtain ⟨_,_,made⟩ := unpack made
    obtain ⟨arr,_,made⟩ := unpack made
    cases made
    obtain ⟨_,_,run⟩ := unpack run
    cases run
    exact Heap.allocate_preserves hit arr

theorem Ready.target (ok : Ready p h c) :
    ∃ o, c.start.node c.slots.target = some o ∧ c.after.node c.slots.target = some o := by
  have present := (Bool.and_eq_true_iff.mp ok.checked).2
  cases hit : c.start.node c.slots.target with
  | none => rw [hit] at present; cases present
  | some o => exact ⟨o,rfl,Body.preserves hit ok.evaluated⟩

theorem Ready.forwards (ok : Ready p h c) (hit : c.after.node c.slots.target = some o) :
    Objects.Enumerate.Forwards c.ops c.after c.slots.proxy o := by
  have fallback : c.hooks.lookup c.after c.slots.handler .own = (.normal none,c.after) := rfl
  have live : c.hooks.link c.after c.slots.proxy = .live c.slots.target c.slots.handler :=
    ok.trapped.live
  have base : c.hooks.link c.after c.slots.target = .ordinary := ok.trapped.base
  intro k
  change Proxies.own c.hooks c.after c.slots.proxy k = _
  rw [Proxies.own,Proxies.forwarded live base fallback]
  rw [hit]
  rfl

theorem Ready.returned (ok : Ready p h c) (hit : c.after.node c.slots.target = some o)
    (res : c.result.convert = .normal xs) :
    Objects.Enumerate.Returned c.hooks c.start c.start c.after c.slots.proxy
      c.slots.target c.slots.handler c.slots.fn xs o := by
  exact ⟨ok.trapped,by rw [c.reply,res],hit⟩

theorem Ready.invalid (ok : Ready p h c) (api : API) (bad : c.result.convert = .typeError) :
    c.invoke api = some ⟨.typeError,c.after,[.effect (.keys c.slots.proxy .typeError)]⟩ :=
  ok.trapped.invalid Test262.Enumerate.factory Test262.Enumerate.call Test262.Enumerate.box
    api (by rw [c.reply,bad])

theorem Ready.thrown {err : V} (ok : Ready p h c) (api : API)
    (abrupt : c.result.convert = .throwValue err) :
    c.invoke api = some ⟨.throwValue err,c.after,[.effect (.keys c.slots.proxy (.throwValue err))]⟩ :=
  ok.trapped.abrupt Test262.Enumerate.factory Test262.Enumerate.call Test262.Enumerate.box
    api (by rw [c.reply,abrupt])

theorem Ready.rejected (ok : Ready p h c) (api : API) (res : c.result.convert = .normal xs)
    (hit : c.after.node c.slots.target = some o) (bad : Proxies.honorsKeys o xs ≠ true) :
    c.invoke api = some ⟨.typeError,c.after,[.effect (.keys c.slots.proxy .typeError)]⟩ :=
  (ok.returned hit res).rejected Test262.Enumerate.factory
    Test262.Enumerate.call Test262.Enumerate.box api bad

theorem Ready.projected (ok : Ready p h c) (onlyKeys : Objects.Enumerate.keyOnly api = true)
    (res : c.result.convert = .normal xs) (hit : c.after.node c.slots.target = some o)
    (good : Proxies.honorsKeys o xs = true) (ran : c.invoke api = some out) :
    ∃ j, out.result = .normal j ∧ Objects.Enumerate.Created c.ops.factory c.after
      (Objects.Enumerate.projection o xs api) j out.heap ∧
      out.events = .effect (.keys c.slots.proxy (.normal xs))::
        (Objects.Enumerate.reports o c.slots.proxy xs api ++
          [.array (Objects.Enumerate.projection o xs api) j]) := by
  have start := (ok.returned hit res).accepted Test262.Enumerate.factory
    Test262.Enumerate.call Test262.Enumerate.box api good
  exact Objects.Enumerate.projected_normal onlyKeys (ok.forwards hit) (start.symm.trans ran)
end JsProof.Test262.EnumerateProxy
