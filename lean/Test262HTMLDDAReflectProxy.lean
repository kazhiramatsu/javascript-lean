import Test262HTMLDDAReflectDefine

/-! Reflect.defineProperty through a Proxy with an ordinary target.
All hooks use the observed identities. ToBoolean is HTMLDDA-aware.
The target is inspected by the existing integrity semantics after
the trap body has mutated its state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V key)
open Properties (Fields)

structure Trap where
  effect : Option V
  answer : V

def mark (h : World) (fn owner obj : ObjectId) (k : Key) (id : ObjectId) : World :=
  {h with extra := ⟨fn,owner,obj,k,id⟩ :: h.extra}

def stamp (h : World) (k : Key) (d : Fields) : World :=
  mark (h.allocate (literal d)).2 methodId handler target k h.nodes.length

theorem stamped (h : World) (k : Key) (d : Fields) :
    h.node h.nodes.length = none ∧
    (stamp h k d).node h.nodes.length = some (literal d) ∧
    (stamp h k d).extra = ⟨methodId,handler,target,k,h.nodes.length⟩ :: h.extra :=
  ⟨h.allocate_fresh (literal d),h.node_allocate (literal d),rfl⟩

def enter (t : Trap) (h : World) (k : Key) : Outcome Seen Bool :=
  match t.effect with
  | none => (.normal (HTMLDDA.truth slot t.answer),h)
  | some x => match Objects.set noCall h target k x (.object target) h.nodes.length with
    | some (.normal true,u) => (.normal (HTMLDDA.truth slot t.answer),u)
    | _ => (.typeError,h)

def lookup (h : World) (owner : ObjectId) (op : Proxies.Method) : Outcome Seen (Option ObjectId) :=
  match op with
  | .define => match Objects.get noCall h owner (key "defineProperty") (.object owner)
      h.nodes.length with
    | some (.normal (.object f),t) => (.normal (some f),t)
    | _ => (.typeError,h)
  | _ => (.typeError,h)

def dispatch : Proxies.Hooks Seen := { Proxies.inert with
  link := fun _ i => if i = proxy then .live target handler else .ordinary
  lookup := lookup }

def operations (t : Trap) : Integrity.Proxy.Hooks Seen where
  base := dispatch
  prevent := fun h _ _ _ => (.typeError,h)
  extensible := fun h _ _ _ => (.typeError,h)
  define := fun h fn owner obj k d =>
    if fn = methodId ∧ owner = handler ∧ obj = target then enter t (stamp h k d) k
    else (.typeError,h)

def attempt (t : Trap) (h : World) (k : Key) (d : Fields) :=
  Integrity.Proxy.define (operations t) h proxy k d

theorem dispatched {h u : World} {k d}
    (found : lookup h handler .define = (.normal (some methodId),u)) (t : Trap) :
    attempt t h k d =
      Integrity.Proxy.finishDefine target k d (enter t (stamp u k d) k) := by
  unfold attempt Integrity.Proxy.define
  rw [Proxies.trapped_after_lookup (hooks := (operations t).base) (h := h) (i := proxy)
    (t := target) (handler := handler) (method := .define) (f := methodId) (h' := u) (by rfl) (by rfl) found]
  rfl

theorem falsy {h u : World} {k d answer}
    (found : lookup h handler .define = (.normal (some methodId),u))
    (no : HTMLDDA.truth slot answer = false) :
    attempt ⟨none,answer⟩ h k d = some (.normal false,stamp u k d) := by
  rw [dispatched found]
  change Integrity.Proxy.finishDefine target k d
    (.normal (HTMLDDA.truth slot answer),stamp u k d) = _
  rw [no]
  rfl

theorem post_trap {h u v : World} {t k d o}
    (found : lookup h handler .define = (.normal (some methodId),u))
    (called : enter t (stamp u k d) k = (.normal true,v))
    (node : v.node target = some o) :
    attempt t h k d =
      Proxies.checked (Integrity.Proxy.honorsDefine o k d) v true := by
  rw [dispatched found,called,Integrity.Proxy.finishDefine]
  change ((v.node target).bind _) = _
  rw [node]
  rfl

def response : Objects.Completion Bool → Reply
  | .normal b => status b
  | .typeError => .typeError
  | .throwValue x => .thrown x

def via (t : Trap) (h : World) (k : Key) : Option (Reply × World) := do
  let (.normal d,v) ← convert h | none
  let (out,u) ← attempt t v k d
  return (response out,u)

def Via (t : Trap) (h : World) (k : Key) (r : Reply) (u : World) :=
  ∃ d v out, Converted h v d ∧ attempt t v k d = some (out,u) ∧ r = response out

theorem via_sound {t h k r u} (ok : via t h k = some (r,u)) : Via t h k r u := by
  unfold via at ok
  obtain ⟨⟨c,v⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal d =>
    obtain ⟨⟨out,w⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨d,v,out,converts got,ran,rfl⟩
  | _ => cases rest

end JsProof.Test262.HTMLDDAReflect
