import ObjectProxyDispatch

/-!
ECMA-262 (2025) §§7.2.2 and 10.5.8. A missing get trap delegates with
the original receiver. The invocations on an ordinary target use the
existing post-call descriptor check. A trapping proxy over another proxy
is outside this reader. Nested trap-free forwarding and IsArray have no
such restriction. Fuel exhaustion always returns none.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Proxies.Chain
open Values

variable {S : Type}

def isArray (hooks : Hooks S) (brand : Direct S Bool) (h : Heap S) :
    Nat → ObjectId → Option (Outcome S Bool)
  | 0,_ => none
  | depth+1,i =>
    match hooks.link h i with
    | .ordinary => brand h i
    | .revoked => some (.typeError,h)
    | .live target _ => isArray hooks brand h depth target

def read (hooks : Hooks S) (call : Calls S) (k : Key) (receiver : Value) :
    Nat → Direct S Value
  | 0,_,_ => none
  | depth+1,h,i =>
    match hooks.link h i with
    | .ordinary => Objects.get call h i k receiver h.nodes.length
    | .revoked => some (.typeError,h)
    | .live target handler =>
      (hooks.lookup h handler .read).bind fun trap t =>
        match trap with
        | none => read hooks call k receiver depth t target
        | some f =>
          if hooks.link h target = .ordinary then
            validate target (hooks.read t f handler target k receiver)
              (fun o value => honorsRead value (o.own k))
          else none

variable {hooks : Hooks S} {brand : Direct S Bool} {call : Calls S}
  {h u t : Heap S} {k : Key} {i target handler f depth : Nat} {receiver : Value}

theorem transparent (live : hooks.link h i = .live target handler) :
    isArray hooks brand h (depth+1) i = isArray hooks brand h depth target := by
  rw [isArray,live]

theorem revoked (dead : hooks.link h i = .revoked) :
    isArray hooks brand h (depth+1) i = some (.typeError,h) ∧
    read hooks call k receiver (depth+1) h i = some (.typeError,h) := by
  constructor
  · rw [isArray,dead]
  · rw [read,dead]

theorem forwarded (live : hooks.link h i = .live target handler)
    (missing : hooks.lookup h handler .read = (.normal none,t)) :
    read hooks call k receiver (depth+1) h i = read hooks call k receiver depth t target := by
  rw [read,live]
  dsimp only
  rw [missing]
  rfl

theorem nested {other otherHandler} (outer : hooks.link h i = .live target handler)
    (a : hooks.lookup h handler .read = (.normal none,u))
    (inner : hooks.link u target = .live other otherHandler)
    (b : hooks.lookup u otherHandler .read = (.normal none,t))
    (base : hooks.link t other = .ordinary) :
    read hooks call k receiver (depth+3) h i =
      Objects.get call t other k receiver t.nodes.length := by
  rw [forwarded outer a,forwarded inner b,read,base]

theorem trapped (live : hooks.link h i = .live target handler)
    (ordinary : hooks.link h target = .ordinary)
    (found : hooks.lookup h handler .read = (.normal (some f),u)) :
    read hooks call k receiver (depth+1) h i =
      Proxies.get hooks call h i k receiver := by
  rw [read,live]
  dsimp only
  rw [found,Proxies.get,trapped_after_lookup live ordinary found]
  dsimp only [Outcome.bind]
  exact ite_eq_left ordinary

theorem checked {o : Object} {v : Value}
    (live : hooks.link h i = .live target handler)
    (ordinary : hooks.link h target = .ordinary)
    (found : hooks.lookup h handler .read = (.normal (some f),u))
    (answer : hooks.read u f handler target k receiver = (.normal v,t))
    (after : t.node target = some o) :
    read hooks call k receiver (depth+1) h i =
      Proxies.checked (honorsRead v (o.own k)) t v := by
  rw [trapped live ordinary found,Proxies.get,trapped_after_lookup live ordinary found,
    answer,validate_normal after]

end JsProof.Objects.Proxies.Chain
