import Test262LiteralMethodInvoke

/-!
The promise instanceof observation traverses the actual ordinary prototype chain. The asynchronous entry has no throws or intervening user operations. Its empty body returns undefined synchronously and schedules no job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open GeneratorMeta (unpack repack)


/-- NewPromiseCapability followed by immediate completion of the empty
body. The pair remembers the promise's object and internal ledger key. -/
def promiseResult (h : Store) : Option (ObjectId × Store) := do
  let (i,t) := h.allocate {prototype := some promiseProto}
  let q := h.extra.promises
  let u ← q.alloc.settle q.fresh (.fulfilled (.scalar .undef))
  pure (i,{t with extra := {t.extra with promises := u,results := (i,q.fresh)::t.extra.results}})

def tested (h : Store) (id : ObjectId) : Option Bool := do
  let p ← h.node id
  Objects.Prototypes.walk h promiseProto p.prototype h.nodes.length

theorem settled (h : Store) : ∃ i t, promiseResult h = some (i,t) ∧
    h.node i = none ∧ t.node i = some {prototype := some promiseProto} ∧
    t.extra.results = (i,h.extra.promises.fresh)::h.extra.results ∧
    t.extra.promises.lookup h.extra.promises.fresh = some (.settled (.fulfilled (.scalar .undef))) ∧
    t.extra.promises.queue = h.extra.promises.queue ∧
    t.extra.promises.unhandled = h.extra.promises.unhandled := by
  let proto : Object := {prototype := some promiseProto}
  let p := h.allocate proto
  let q := h.extra.promises
  let r := Async.Outcome.fulfilled (.scalar .undef)
  let u := q.alloc.notify q.fresh [] r
  have completed : q.alloc.settle q.fresh r = some u :=
    Async.State.settle_pending q.allocated _ rfl
  let extra := {p.2.extra with promises := u,results := (p.1,q.fresh)::p.2.extra.results}
  refine ⟨p.1,({p.2 with extra} : Store),repack completed rfl,h.allocate_fresh _,
    h.node_allocate _,rfl,q.alloc.put_here _ _,?_,rfl⟩
  exact List.append_nil _

theorem tested_iff {h i} : tested h i = some true ↔
    ∃ o, h.node i = some o ∧ Objects.Prototypes.leads h o.prototype promiseProto ∧
      ∃ b, Objects.Prototypes.walk h promiseProto o.prototype h.nodes.length = some b := by
  constructor
  · intro ok
    obtain ⟨o,found,walk⟩ := unpack ok
    exact ⟨o,found,(Objects.Prototypes.walk_iff walk).mp rfl,true,walk⟩
  · rintro ⟨o,found,lead,b,walk⟩
    have eq := (Objects.Prototypes.walk_iff walk).mpr lead
    subst b
    exact repack found walk

def asyncEmpty (h : Store) (id : ObjectId) (receiver : ObjectId) : Option (ObjectId × Store) := do
  let (f,t) ← enter h id (.explicit receiver) []
  let .asyncMethod := f.code.kind | none
  let .empty := f.code.body | none
  promiseResult (record t .body)

theorem async_return {h id receiver f t}
    (call : Entered h id (.explicit receiver) [] f t)
    (tag : f.code.kind = .asyncMethod) (body : f.code.body = .empty) :
    asyncEmpty h id receiver = promiseResult (record t .body) := by
  rw [asyncEmpty,enter_iff.mpr call]
  simp only [Option.bind_eq_bind,Option.bind_some,tag,body]

end JsProof.Test262.LiteralMethod
