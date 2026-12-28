import ObjectFreshSeal
import ObjectIntegrityProxy

/-! A trap-free Proxy over an empty target. [[OwnPropertyKeys]] uses
a fresh lookup on the post-prevention heap. The public result stays
the proxy while the target becomes nonextensible. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Integrity.Fresh
variable {S : Type} {h : Heap S} {i target handler : ObjectId} {o : Object}

def forwards (hooks : Proxy.Hooks S) (h : Heap S) (i target handler : ObjectId)
    (method : Proxies.Method) :=
  hooks.base.link h i = .live target handler ∧ hooks.base.link h target = .ordinary ∧
  hooks.base.lookup h handler method = (.normal none,h)

theorem on_forward (hooks : Proxy.Hooks S)
    (slot : h.node target = some o) (empty : o.properties = [])
    (before : forwards hooks h i target handler .preventExtensions)
    (after : forwards hooks (h.setNode target (close o)) i target handler .keys) :
    Seals (Proxy.ops hooks) h i target o := by
  apply on_empty slot empty
  · dsimp only [Proxy.ops,Proxy.prevent]
    rw [Proxies.forwarded before.1 before.2.1 before.2.2]
    dsimp only [ordinary]
    rw [slot]
    rfl
  · dsimp only [Proxy.ops,Proxies.keys]
    rw [Proxies.forwarded after.1 after.2.1 after.2.2,Heap.node_setNode slot]
    have noKeys : (close o).ownKeys = [] := by
      rw [Object.ownKeys,Object.creationOrder,show (close o).properties = [] from empty]
      rfl
    dsimp only [Option.map]
    rw [noKeys]

-- The procedural projection supports only the two trap lookups of
-- this operation. It consults the actual handler and prototype chain.
def preventKey := Key.string [112,114,101,118,101,110,116,69,120,116,101,110,115,105,111,110,115]
def ownKeysKey := Key.string [111,119,110,75,101,121,115]

def missing (h : Heap S) (handler : ObjectId) (key : Key) : Outcome S (Option ObjectId) :=
  match Objects.search h handler key h.nodes.length with
  | some none => (.normal none,h)
  | _ => (.typeError,h)

def forwarding (i target handler : ObjectId) : Proxy.Hooks S where
  base := { Proxies.inert with
    link := fun _ j => if j == i then .live target handler else .ordinary
    lookup := fun h id m => match m with
      | .preventExtensions => missing h id preventKey
      | .keys => missing h id ownKeysKey
      | _ => (.typeError,h) }
  prevent := fun h _ _ _ => (.typeError,h)
  extensible := fun h _ _ _ => (.typeError,h)
  define := fun h _ _ _ _ _ => (.typeError,h)

def literal : Object := { prototype := some 0 }

def freshProxy (slots : S) : Heap S := ⟨[{},literal,literal,{}],slots⟩

theorem proxy_result (slots : S) :
    Seals (Proxy.ops (forwarding 3 1 2)) (freshProxy slots) 3 1 literal :=
  on_forward _ (handler := 2) rfl rfl ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

theorem target_only (slots : S) :
    (post (freshProxy slots) 1 literal).node 3 = (freshProxy slots).node 3 ∧
    (post (freshProxy slots) 1 literal).node 2 = (freshProxy slots).node 2 ∧
    (post (freshProxy slots) 1 literal).node 1 = some {literal with extensible := false} :=
  ⟨(frame (proxy_result slots)).2.2 3 (by decide),
    (frame (proxy_result slots)).2.2 2 (by decide),(frame (proxy_result slots)).1⟩

end JsProof.Objects.Integrity.Fresh
