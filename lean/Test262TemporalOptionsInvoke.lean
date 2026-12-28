import Test262TemporalOptionsRealm

/-!
In the object case the options argument exists before entering
the method. For string shorthand only the primitive is an argument,
and the algorithm creates its own bag after the receiver check.
A difference converts its other operand before inspecting options.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOptions
open Objects Objects.Temporal
open Objects.Temporal.Options (Field Kind Step Group First Decision)
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Values (Text)

variable {S : Type} {r : Realm} {w t : World S} {i j : ObjectId} {p : Program}
  {q : Request} {x : Text} {strict : Bool}

def argument (p : Program) (w : World S) (x : Text) : Objects.Value :=
  if p.request.style = .shorthand then .primitive (.text x)
  else .object w.heap.nodes.length

def args (p : Program) (w : World S) (i j : ObjectId) (x : Text) : List Objects.Value :=
  if p.kind = .difference then [.object (p.other i j),argument p w x] else [argument p w x]

def atEntry (w u : World S) (q : Request) : World S :=
  if q.style = .shorthand then w else u

theorem through (q : Request) (pres : w.extendsHeap t) : w.extendsHeap (atEntry w t q) := by
  unfold atEntry
  split
  · exact World.unchanged _
  · exact pres

structure CheckedRead (r : Realm) (p : Program) (i j : ObjectId) (x : Text)
    (w u v t : World S) (s : Options.Step) : Prop where
  property : TemporalInvalid.MemberLookup r p.site w (p.receiver i j)
  enter : TemporalInvalid.Enters p.site (atEntry w u p.request) (p.receiver i j) (args p w i j x)
  fresh : w.heap.node w.heap.nodes.length = none
  setup : u = w.push (p.request.bag r x) none
  convert : Convert r u p i j v
  key : s.field = p.request.key
  observed : ReadTo v w.heap.nodes.length p.kind (p.request.lookup x) p.order s
    (Options.untilError p.kind (p.request.lookup x) p.order)
  rangeError : TemporalInvalid.Caught r v t

def Invoke (strict : Bool) (r : Realm) (p : Program) (i j : ObjectId) (x : Text)
    (w t : World S) : Prop :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target ∧ r.calls r.fn = true ∧
  ∃ u v s, CheckedRead r p i j x w u v t s

theorem invoke (strict : Bool) (h : Context r w p i j) (ok : Checked p)
    (bad : rejected p x = true) :
    ∃ t, Invoke strict r p i j x w t ∧ w.extendsHeap t := by
  obtain ⟨s,key,err⟩ := failed bad
  have recvr := h.pair.receiver ok
  have member := recvr.method h.live ok.prototype
  let u := w.push (p.request.bag r x) none
  obtain ⟨fresh,node,_,_,wu⟩ := created h.clean p.request x
  have entry := TemporalInvalid.enters (recvr.preserved (through p.request wu)) (args p w i j x)
  obtain ⟨v,conversion,uv⟩ := converted (h.pair.preserved wu)
  have wv := World.append wu uv
  have later := h.preserved wv
  have get := visible later.clean (uv.2 _ _ node).1
  have trace := readTo get err
  obtain ⟨t,caught,vt⟩ := TemporalInvalid.caught later.live
  exact ⟨t,⟨h.live.resolved strict,h.live.callable,u,v,s,member,entry,
    fresh,rfl,conversion,key,trace,caught⟩,World.append wv vt⟩

theorem CheckedRead.error {u v : World S} {s}
    (h : CheckedRead r p i j x w u v t s) :
    Options.errorAt p.kind (p.request.lookup x) p.order = some s ∧
    p.request.lookup x s.field = some x ∧ s.check p.kind (p.request.lookup x) = .outOfRange :=
  actual_string h.observed h.key

end JsProof.Test262.TemporalOptions
