import ObjectEnumerateOrder
import ObjectProxyAssign

/-!
ECMA-262 (2025) §10.5.11. All six APIs first validate the complete trap
result against the post-call target. No projection examines the keys until
that operation succeeds. A failure has no getter or allocation suffix.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate

variable {S : Type}

def proxied (factory : Arrays.Factory S) (hooks : Proxies.Hooks S)
    (call : Calls S) (box : Assign.Boxing S := Assign.noBox) : Ops S :=
  ⟨Proxies.methods hooks call box,factory⟩

variable {hooks : Proxies.Hooks S}
  {h ready after : Heap S} {proxy target handler trap : ObjectId}
  {xs : List Key} {o : Object} {k : Key} {d : Descriptor} {err : Value}

structure Trapped (hooks : Proxies.Hooks S) (h ready : Heap S)
    (proxy target handler trap : ObjectId) : Prop where
  live : hooks.link h proxy = .live target handler
  base : hooks.link h target = .ordinary
  found : hooks.lookup h handler .keys = (.normal (some trap),ready)

structure Returned (hooks : Proxies.Hooks S) (h ready after : Heap S)
    (proxy target handler trap : ObjectId) (xs : List Key) (o : Object)
    : Prop extends Trapped hooks h ready proxy target handler trap where
  result : hooks.keys ready trap handler target = (.normal xs,after)
  post : after.node target = some o

variable (factory : Arrays.Factory S) (call : Calls S) (box : Assign.Boxing S) (api : Method)

theorem Trapped.abrupt (hook : Trapped hooks h ready proxy target handler trap)
    (failure : hooks.keys ready trap handler target = (.throwValue err,after)) :
    run (proxied factory hooks call box) h api (.object proxy) =
      some ⟨.throwValue err,after,[.effect (.keys proxy (.throwValue err))]⟩ := by
  apply keys_thrown
  change Proxies.keys hooks h proxy = _
  rw [Proxies.keys,Proxies.trapped_after_lookup hook.live hook.base hook.found,failure]
  rfl

theorem Trapped.invalid (hook : Trapped hooks h ready proxy target handler trap)
    (failure : hooks.keys ready trap handler target = (.typeError,after)) :
    run (proxied factory hooks call box) h api (.object proxy) =
      some ⟨.typeError,after,[.effect (.keys proxy .typeError)]⟩ := by
  apply keys_failed
  change Proxies.keys hooks h proxy = _
  rw [Proxies.keys,Proxies.trapped_after_lookup hook.live hook.base hook.found,failure]
  rfl

variable (res : Returned hooks h ready after proxy target handler trap xs o)
include res

theorem Returned.accepted (valid : Proxies.honorsKeys o xs = true) :
    run (proxied factory hooks call box) h api (.object proxy) =
      (runPhase (proxied factory hooks call box) after (fromKeys api proxy xs)).map
        (Trace.prepend [.effect (.keys proxy (.normal xs))]) := by
  apply snapshot
  change Proxies.keys hooks h proxy = _
  rw [Proxies.keys_normal res.live res.base res.found res.result res.post,
    Proxies.checked,ite_eq_left valid]

theorem Returned.rejected (bad : Proxies.honorsKeys o xs ≠ true) :
    run (proxied factory hooks call box) h api (.object proxy) =
      some ⟨.typeError,after,[.effect (.keys proxy .typeError)]⟩ := by
  apply keys_failed
  change Proxies.keys hooks h proxy = _
  rw [Proxies.keys_normal res.live res.base res.found res.result res.post,
    Proxies.checked,ite_eq_right bad]

theorem Returned.duplicate (repeatKey : ¬ xs.Nodup) :
    run (proxied factory hooks call box) h api (.object proxy) =
      some ⟨.typeError,after,[.effect (.keys proxy .typeError)]⟩ :=
  res.rejected factory call box api (fun good =>
    repeatKey ((Proxies.honorsKeys_iff _ _).mp good).1)

theorem Returned.omitted (present : o.own k = some d)
    (fixed : d.configurable = false) (missing : k ∉ xs) :
    run (proxied factory hooks call box) h api (.object proxy) =
      some ⟨.typeError,after,[.effect (.keys proxy .typeError)]⟩ :=
  res.rejected factory call box api (fun good => missing (Proxies.fixed_key present fixed good))

theorem Returned.closed (nonextensible : o.extensible = false)
    (mismatch : ¬ (k ∈ xs ↔ k ∈ o.ownKeys)) :
    run (proxied factory hooks call box) h api (.object proxy) =
      some ⟨.typeError,after,[.effect (.keys proxy .typeError)]⟩ :=
  res.rejected factory call box api (fun good =>
    mismatch (((Proxies.closed_keys nonextensible).mp good).2 k))

end JsProof.Objects.Enumerate
