import Test262IteratorProxyFieldReport

/-! Post-order trap observations. With an existing writable field the
proxy receiver first reports its descriptor, then receives a value-only
definition. Both operations finish before the outer set is logged. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyField
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell root stuck)
open IteratorTrap (Graph actual emit Emitted emitted entry)
open IteratorProxyCounter (field mutable_field update)
open Reflection.Trap (arguments)

def define (g : Graph) (k : Key) (v : V) : Proxies.Trapped Cell Bool :=
    fun h fn handler target => do
  guard (decide (actual g h fn handler target (.object g.proxy)))
  let (args,t) := arguments root target h (update k v)
  let (.normal true,z) ← Proxies.ordinaryDefine .valueOnly k v t target | none
  let u ← emit z g.relay.log "defineProperty" args
  let w ← field u target k
  guard (decide (w = v))
  return (.normal true,u)

theorem defined {g h fn handler target k v out}
    (ok : define g k v h fn handler target = some out) :
    actual g h fn handler target (.object g.proxy) ∧
    ∃ z u o,
      Proxies.ordinaryDefine .valueOnly k v (arguments root target h (update k v)).2 target =
        some (.normal true,z) ∧
      Emitted z g.relay.log "defineProperty" (arguments root target h (update k v)).1 u ∧
      u.node target = some o ∧ o.own k = some (.fresh v) ∧ out = (.normal true,u) := by
  obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,applied,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    obtain ⟨u,push,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨w,found,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,same,done⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨o,has,own⟩ := mutable_field found
    cases eq
    cases of_decide_eq_true (guarded same)
    exact ⟨of_decide_eq_true (guarded test),_,u,o,applied,emitted push,has,own,
      (Option.some.inj done).symm⟩
  · cases rest

def defineVia (nested : Bool) (g : Graph) (h : Memory) (k : Key) (v : V) :=
  Proxies.dispatch (inspecting nested g) .define (Proxies.ordinaryDefine .valueOnly k v)
    (define g k v) h g.proxy

def setEntry : List V → Option V
  | [.object _,.primitive (.text k),.primitive (.number n),.object _] => do
    let s ← NumberText.render n
    return entry "set" (ArrayJoin.render [44] 0 [] [k,s])
  | _ => none

def write (nested : Bool) (g : Graph) (h : Memory) (fn handler target : ObjectId)
    (k : Key) (v receiver : V) : Option (Outcome Cell Bool) := do
  guard (decide (actual g h fn handler target receiver))
  let _ ← field h target k
  let (.normal (some (.data _ true true true)),t) ←
    Proxies.own (inspecting nested g) h g.proxy k | none
  let (.normal true,u) ← defineVia nested g t k v | none
  let text ← setEntry (arguments root target h (.write k v receiver)).1
  return (.normal true,← Iteration.Append.push u g.relay.log [text])

theorem write_order {nested g h fn handler target k v receiver out}
    (ok : write nested g h fn handler target k v receiver = some out) :
    actual g h fn handler target receiver ∧
    ∃ o old w t u text z,
      h.node target = some o ∧ o.own k = some (.fresh old) ∧
      Proxies.own (inspecting nested g) h g.proxy k = some (.normal (some (.fresh w)),t) ∧
      defineVia nested g t k v = some (.normal true,u) ∧
      setEntry (arguments root target h (.write k v receiver)).1 = some text ∧
      Iteration.Append.push u g.relay.log [text] = some z ∧ out = (.normal true,z) := by
  obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨old,found,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,descriptor,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,node,own⟩ := mutable_field found
  split at rest
  next eq =>
    cases eq
    obtain ⟨_,applied,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next eq =>
      cases eq
      obtain ⟨text,seen,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨z,push,done⟩ := Assign.bind_some_iff.mp rest
      exact ⟨of_decide_eq_true (guarded test),o,old,_,_,_,text,z,node,own,descriptor,applied,
        seen,push,(Option.some.inj done).symm⟩
    · cases rest
  · cases rest

def proxy (nested : Bool) (g : Graph) : Proxies.Hooks Cell :=
  { inspecting nested g with write := fun h fn handler target k v receiver =>
      (write nested g h fn handler target k v receiver).getD (.typeError,(stuck h).2) }

end JsProof.Test262.IteratorProxyField
