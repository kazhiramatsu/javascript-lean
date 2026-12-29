import Test262IteratorProxyMapCalls

/-! Enter map on the newly bound receiver, then capture next exactly
once. A later request uses the saved record and that receiver's own
handler when looking up return. No helper body runs during setup. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyMap
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response data root closure commit)
open IteratorTrap (Graph)
open IteratorInputs (callback)
open IteratorRelay (binding)
open Iteration
open Iteration.Helper (Request phase)
open IteratorPlan (staticRead static_get)

def context (g : Graph) (b : Body) := {IteratorInputs.context with hooks := hooks g b}

def prepare (g : Graph) (b : Body) (h : Memory) : Option (Graph × ObjectId × Memory) := do
  let (.normal (.object fn),t) ← ProxyGuard.read (proxy g) (context g b)
    g.proxy h (key "map") | none
  let ⟨target,.object receiver,[]⟩ ← binding t fn | none
  guard (decide (target = IteratorPlan.Method.map.id ∧ receiver ≠ g.proxy))
  let p := graph g.relay.log g.target receiver
  let (.normal (none,r),u) ← ProxyGuard.enter (proxy p) (context p b)
    .fixed .function t (.object callback) p.proxy | none
  let (.normal (.object id),z) := IteratorTrace.createHelper u r (.map callback) | none
  guard (!(data z).invalid)
  return (p,id,z)

def Prepared (g : Graph) (b : Body) (h : Memory) (p : Graph) (id : ObjectId) (z : Memory) :=
  ∃ fn t receiver r u,
    ProxyGuard.read (proxy g) (context g b) g.proxy h (key "map") =
      some (.normal (.object fn),t) ∧
    binding t fn = some ⟨IteratorPlan.Method.map.id,.object receiver,[]⟩ ∧
    receiver ≠ g.proxy ∧ p = graph g.relay.log g.target receiver ∧
    ProxyGuard.Entered (proxy p) (context p b) .fixed .function t (.object callback) p.proxy
      (.normal (none,r),u) ∧
    IteratorTrace.createHelper u r (.map callback) = (.normal (.object id),z) ∧
    (data z).invalid = false

theorem prepared {g b h p id z} (ok : prepare g b h = some (p,id,z)) :
    Prepared g b h p id z := by
  obtain ⟨first,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next eq =>
    cases eq
    obtain ⟨bound,lookup,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next =>
      obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨record,captured,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨target,fresh⟩ := of_decide_eq_true (guarded test)
      rw [target] at lookup
      split at rest
      next eq =>
        cases eq
        split at rest
        next built =>
          obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp rest
          cases done
          exact ⟨_,_,_,_,_,read,lookup,fresh,rfl,ProxyGuard.enter_iff.mp captured,built,
            IteratorTrace.false_of_guard valid⟩
        · cases rest
      · cases rest
    · cases rest
  · cases rest

def saved (id : ObjectId) (h : Memory) (f : IteratorTrace.Frame) (z : Response) : Response :=
  let cursor := match z.2.extra.phase with
    | .suspendedYield none => f.cursor.advance
    | _ => f.cursor
  commit id h.extra.phase z {f with cursor := cursor}

def request (g : Graph) (b : Body) (id : ObjectId) (h : Memory)
    (q : Request) : Option Response := do
  guard (decide (staticRead h id (IteratorFrom.property q) =
    some (.object (IteratorConsumer.function q))))
  let f ← (data h).frames.lookup id
  guard (decide (f.outer.iterator = g.proxy ∧ f.cursor.op = .map callback))
  let out ← ProxyMap.resume (proxy g) (closure (hooks g b) f)
    callback f.cursor.index root (phase h f.phase) q
  guard (!(data out.2).invalid)
  return saved id h f out

def Requested (g : Graph) (b : Body) (id : ObjectId) (h : Memory) (q : Request) (z : Response) :=
  (∀ call, Get call h id (IteratorFrom.property q) (.object id) h.nodes.length
    (.normal (.object (IteratorConsumer.function q)),h)) ∧ ∃ f out,
    (data h).frames.lookup id = some f ∧ f.outer.iterator = g.proxy ∧
    f.cursor.op = .map callback ∧
    ProxyMap.Resumed (proxy g) (closure (hooks g b) f)
      callback f.cursor.index root (phase h f.phase) q out ∧
    (data out.2).invalid = false ∧ z = saved id h f out

theorem requested {g b id h q z} (ok : request g b id h q = some z) :
    Requested g b id h q z := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,lookup,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,ran,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨same,kind⟩ := of_decide_eq_true (guarded test)
  exact ⟨static_get (of_decide_eq_true (guarded read)),f,out,lookup,same,kind,
    ProxyMap.resume_iff.mp ran,IteratorTrace.false_of_guard valid,(Option.some.inj done).symm⟩

end JsProof.Test262.IteratorProxyMap
