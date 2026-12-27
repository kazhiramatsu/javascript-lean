import Test262SuperMethodGet

/-!
For each lookup, build an actual two-level prototype chain, give the
receiver shadowing fields, invoke its method and read through SuperRef.
Record both the value and the exact owner reached by Search.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperMethod
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

def parent (h : World) (id base : ObjectId) : Option World := do
  let (.normal v,t) ← Prototypes.objectSet Proxies.inert h (.object id) (.object base) | none
  guard (decide (v = .object id))
  return t

def data (s : Text) := Value.primitive (.text s)

def define (strict : Bool) (h : World) (id : ObjectId) (k : String) (v : Text) :
    Option World := do
  let (.normal (),t) ← Objects.Assignment.Property.write plain strict h
    (.object id,str k) (data v) | none
  return t

structure Chain where
  first : ObjectId
  middle : ObjectId
  home : ObjectId
  method : ObjectId
  heap : World

def Data.classes (strict : Bool) (d : Data) : Option Chain := do
  let (a,t) := declare Delete.initial none
  let (b,t) := declare t (some a)
  let (c,t) := declare t (some b)
  let (fn,t) ← install .cls t c.prototype
  let t ← define strict t a.prototype "fromA" d.baseA
  let t ← define strict t a.prototype "fromB" d.baseB
  let t ← define strict t b.prototype "fromB" d.middleB
  let t ← define strict t c.prototype "fromA" d.ownA
  let t ← define strict t c.prototype "fromB" d.ownB
  return ⟨a.prototype,b.prototype,c.prototype,fn,t⟩

def ordinary (pairs : List (Key × V)) : Object :=
  {prototype := some ObjectBox.Brand.ordinary.prototype,
    properties := pairs.map (fun p => (p.1,.fresh p.2))}

def Data.objects (d : Data) : Option Chain := do
  let (a,t) := Delete.initial.allocate (ordinary [(key "fromA",data d.baseA),(key "fromB",data d.baseB)])
  let (b,t) := t.allocate (ordinary [(key "fromB",data d.middleB)])
  let t ← parent t b a
  let (obj,t) := t.allocate (ordinary [(key "fromA",data d.ownA),(key "fromB",data d.ownB)])
  let (fn,t) ← install .literal t obj
  let t ← parent t obj b
  return ⟨a,b,obj,fn,t⟩

def Data.build (strict : Bool) (d : Data) : Host → Option Chain
  | .cls => d.classes strict
  | .literal => d.objects

def Chain.enter (c : Chain) (strict : Bool) : Option Scope := do
  let o ← c.heap.node c.home
  guard (decide (o.prototype = some c.middle))
  guard (decide (c.home ≠ c.middle) && decide (c.home ≠ c.first))
  SuperMethod.enter strict c.heap c.home c.home c.method

def Chain.owner (c : Chain) (q : Query) :=
  if q.name.text = GeneratorMeta.ascii "fromA" then c.first else c.middle

def Chain.find (c : Chain) (q : Query) (expected : Text) : Bool :=
  decide (Objects.search c.heap c.middle (.string q.name.text) c.heap.nodes.length =
    some (some ⟨c.owner q,.fresh (data expected)⟩))

def Chain.check (c : Chain) (s : Scope) (q : Query) (expected : Text) : Bool :=
  match q.run s c.heap with
  | some (.normal result,_) => decide (result = data expected) && c.find q expected
  | _ => false

def Chain.Read (c : Chain) (s : Scope) (q : Query) (expected : Text) : Prop :=
  q.Read s c.heap (data expected) c.heap ∧
  Search c.heap c.middle (.string q.name.text) c.heap.nodes.length
    (some ⟨c.owner q,.fresh (data expected)⟩) ∧ c.owner q ≠ c.home

variable {c : Chain} {s : Scope} {q : Query} {expected : Text} {strict : Bool}

theorem Chain.entered (ok : c.enter strict = some s) :
    s = ⟨c.home,c.home,strict⟩ ∧
    (∃ o, c.heap.node c.home = some o ∧ o.prototype = some c.middle) ∧
    ∀ q, c.owner q ≠ c.home := by
  unfold enter at ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,parent,ok⟩ := unpack ok
  obtain ⟨_,different,call⟩ := unpack ok
  have ids := guarded different
  rw [Bool.and_eq_true] at ids
  refine ⟨(SuperMethod.entered call).1,⟨_,node,of_decide_eq_true (guarded parent)⟩,?_⟩
  intro query
  unfold owner
  split
  · exact Ne.symm (of_decide_eq_true ids.2)
  · exact Ne.symm (of_decide_eq_true ids.1)

theorem Chain.check_iff (ok : c.enter strict = some s) :
    c.check s q expected = true ↔ c.Read s q expected := by
  obtain ⟨rfl,⟨o,node,proto⟩,other⟩ := c.entered ok
  unfold check
  constructor
  · intro valid
    cases outcome : q.run ⟨c.home,c.home,strict⟩ c.heap with
    | none => rw [outcome] at valid;cases valid
    | some pair =>
      rw [outcome] at valid
      obtain ⟨status,t⟩ := pair
      cases status <;> try cases valid
      rw [Bool.and_eq_true] at valid
      rw [of_decide_eq_true valid.1] at outcome
      have found := of_decide_eq_true valid.2
      have ran := query_iff.mp outcome
      obtain ⟨_,_,home,parent,got⟩ := ran.2.2
      dsimp only at home got
      cases Option.some.inj (home.symm.trans node)
      cases Option.some.inj (parent.symm.trans proto)
      have exactGet := Objects.get_iff.mp got
      rw [Objects.get,found] at exactGet
      cases exactGet
      exact ⟨ran,search_iff.mpr found,other q⟩
  · rintro ⟨read,found,_⟩
    rw [query_iff.mpr read]
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true rfl,decide_eq_true found.run⟩

def Probe.run (strict : Bool) (host : Host) (p : Probe) : Option World := do
  let c ← p.values.build strict host
  let s ← c.enter (host.strict strict)
  guard (c.check s p.first p.expectedA)
  guard (c.check s p.second p.expectedB)
  return c.heap

def Probe.Passed (strict : Bool) (host : Host) (p : Probe) (h : World) : Prop :=
  ∃ c s, p.values.build strict host = some c ∧ c.enter (host.strict strict) = some s ∧
    c.Read s p.first p.expectedA ∧ c.Read s p.second p.expectedB ∧ h = c.heap

theorem probe_iff {host : Host} {p : Probe} {h : World} :
    p.run strict host = some h ↔ p.Passed strict host h := by
  unfold Probe.run
  constructor
  · intro ok
    obtain ⟨c,built,ok⟩ := unpack ok
    obtain ⟨s,entered,ok⟩ := unpack ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,second,done⟩ := unpack ok
    cases done
    exact ⟨c,s,built,entered,(c.check_iff entered).mp (guarded first),
      (c.check_iff entered).mp (guarded second),rfl⟩
  · rintro ⟨c,s,built,entered,first,second,rfl⟩
    refine repack built (repack entered (repack (x := ()) ?_ (repack (x := ()) ?_ rfl)))
    · rw [(c.check_iff entered).mpr first];rfl
    · rw [(c.check_iff entered).mpr second];rfl
end JsProof.Test262.SuperMethod
