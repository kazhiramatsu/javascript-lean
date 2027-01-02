import FlowTypedPresenceCheck

/-! Re-read the has method on each call. Retain the selected handler
and target across callbacks. A revoked proxy raises TypeError and an
unsupported nested proxy blocks before any method lookup. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ProxyPresence
open Objects (Heap ObjectId Key)
open Objects.Proxies (honorsOwn)
open Objects.Proxies.Presence (Hooks keyValue)
open ObjectEffect (Code chain next)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  find : ObjectId → Code S Q R (Option ObjectId)
  call : ObjectId → Objects.Value → List Objects.Value → Code S Q R Objects.Value

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (hooks : Hooks S) : Prop where
  find : ∀ id, Implements sys (m.find id) (fun h => hooks.method h id)
  call : ∀ fn receiver args, Implements sys (m.call fn receiver args)
    (fun h => hooks.call h fn receiver args)

variable {m : Methods S Q R} {hooks : Hooks S}

def route (m : Methods S Q R) (target handler : ObjectId) (k : Key) :
    Option ObjectId → Code S Q R Bool
  | none => ordinary target k
  | some trap =>
    next (m.call trap (.object handler) [.object target,keyValue k]) (settle target k)

theorem route_iff (ok : Models sys m hooks) (target handler k fn) :
    Implements sys (route m target handler k fn)
      (Objects.Proxies.Presence.route hooks target handler k fn) := by
  cases fn with
  | none => exact ordinary_iff ..
  | some trap =>
    exact chain (ok.call trap (.object handler) [.object target,keyValue k]) (settle_iff target k)

def dispatch (hooks : Hooks S) (m : Methods S Q R) (i : ObjectId) (k : Key) : Code S Q R Bool :=
  .read fun h =>
    match hooks.link h i with
    | .ordinary => ordinary i k
    | .revoked => .done .typeError
    | .live target handler =>
      if hooks.link h target = .ordinary then
        next (m.find handler) (route m target handler k)
      else .blocked "unsupported nested proxy"

theorem dispatch_iff (ok : Models sys m hooks) (i k) :
    Implements sys (dispatch hooks m i k) (fun h => Objects.Proxies.Presence.run hooks h i k) := by
  intro h out t
  dsimp only [dispatch,Objects.Proxies.Presence.run]
  rw [Runs.read_iff]
  cases hooks.link h i with
  | ordinary => exact ordinary_iff ..
  | revoked => exact Implements.done _
  | live target handler =>
    dsimp only
    split
    · exact chain (ok.find handler) (route_iff ok target handler k)
    · exact Implements.blocked _

theorem trace_iff {e : Expansion (Heap S) Q R} (ok : Models (plain e) m hooks)
    {h t : Heap S} {i : ObjectId} {k : Key} {out : Objects.Completion Bool} :
    VM.Trace e (VM.start (dispatch hooks m i k) h) (VM.start (.done out) t) ↔
      Objects.Proxies.Presence.Executed hooks h i k (out,t) :=
  VM.execution_iff.trans ((dispatch_iff ok i k).trans Objects.Proxies.Presence.run_iff)

end JsProof.Flow.ProxyPresence
