import Test262IteratorNestedRead

/-!
Both getter closures live in the heap. Reading next allocates a new
method with a captured mutable counter. Reading return increments a
separate counter even if the acquired function is never used.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorNested
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorFrom (ObjectResult)
open IteratorInner (Mapper extend methodEffects)
open IteratorTrace (Action Member insert bump action)

abbrev Ready := Actions × ObjectId × Memory

def initial : Memory :=
  IteratorFrom.initial.setNode IteratorTrace.arrayProto
    (IteratorTrace.arrayObject.put (key "values") (hidden IteratorTrace.valuesFn))

def counter (h : Memory) (x : String) (n : Number) :=
  setLocal h x true (.primitive (.number n))

def finiteStep (h : Memory) (limit : Number) (stop more : ObjectResult) : Option Response := do
  let t ← bump h (some "count")
  let .primitive (.number n) ← localValue t "count" | none
  return IteratorTrace.allocate t (IteratorFrom.result (if limit.lt n then stop else more))

def getClose (h : Memory) : Option Response := do
  let t ← bump h (some "returnGets")
  let (id,u) := IteratorTrace.insert t (.action ⟨none,.empty⟩)
  return (.normal (.object id),u)

def getNext (h : Memory) : Option Response := do
  let t ← bump h (some "nextGets")
  let (id,u) := IteratorTrace.insert t .advance
  return (.normal (.object id),u)

def counted (done : Bool) (h : Memory) : Option Response := do
  let t ← bump h (some "count")
  let v ← localValue t "count"
  return IteratorTrace.allocate t {prototype := some root,properties :=
    [(doneKey,.fresh (flag done)),(valueKey,.fresh v)]}

theorem getter_fresh {h out} (ok : getNext h = some out) :
    ∃ t id, bump h (some "nextGets") = some t ∧ t.node id = none ∧
      out.1 = .normal (.object id) ∧
      (data out.2).methods.lookup id = some .advance := by
  obtain ⟨t,changed,eq⟩ := unpack ok
  cases eq
  refine ⟨_,_,changed,t.allocate_fresh {},rfl,?_⟩
  change ((t.nodes.length,IteratorTrace.Code.advance)::(data t).methods).lookup t.nodes.length = _
  have same : (t.nodes.length == t.nodes.length) = true := Nat.beq_refl _
  rw [List.lookup_cons,same]

theorem close_acquired {h out} (ok : getClose h = some out) :
    ∃ t id, bump h (some "returnGets") = some t ∧ t.node id = none ∧
      out.1 = .normal (.object id) ∧
      (data out.2).methods.lookup id = some (.action ⟨none,.empty⟩) := by
  obtain ⟨t,changed,eq⟩ := unpack ok
  cases eq
  refine ⟨_,_,changed,t.allocate_fresh {},rfl,?_⟩
  change ((t.nodes.length,IteratorTrace.Code.action ⟨none,.empty⟩)::(data t).methods).lookup t.nodes.length = _
  have same : (t.nodes.length == t.nodes.length) = true := Nat.beq_refl _
  rw [List.lookup_cons,same]

theorem counted_request {d h out} (ok : counted d h = some out) :
    ∃ t v, bump h (some "count") = some t ∧ localValue t "count" = some v ∧
      out = IteratorTrace.allocate t {prototype := some root,properties :=
        [(doneKey,.fresh (flag d)),(valueKey,.fresh v)]} := by
  obtain ⟨t,inc,rest⟩ := unpack ok
  obtain ⟨v,hit,eq⟩ := unpack rest
  exact ⟨_,_,inc,hit,(Option.some.inj eq).symm⟩

def constant (i : ObjectId) : Mapper := fun h _ _ => some (.normal (.object i),h)

def fromArray (ops : Actions) (h : Memory) (input : Datum) (inner : ObjectId) : Option Ready := do
  let obj ← Arrays.literal (some IteratorTrace.arrayProto) [some (.primitive input)]
  let (id,t) := h.allocate obj
  let (.normal (.object outer),u) ← IteratorStream.access IteratorShape.ordinary t id (key "values") | none
  guard (!(data u).invalid)
  IteratorInner.start ops (constant inner) u outer

def finiteMethods (i next close : ObjectId) (limit : Number) (stop more : ObjectResult) : Actions :=
  ⟨fun _ id => id == next || id == close,
    fun fn self args h => do
      guard (decide (self = .object i) && args.isEmpty)
      if fn = next then finiteStep h limit stop more else getClose h⟩

def finite (v : Datum) (reads start limit : Number) (stop more : ObjectResult) : Option Ready := do
  let h := counter (counter initial "returnGets" reads) "count" start
  let (next,t) := h.allocate func
  let (close,t) := t.allocate func
  let (i,t) := t.allocate {prototype := some root,properties :=
    [(nextKey,.fresh (.object next)),(returnKey,.accessor (some close) none true true)]}
  fromArray (extend (finiteMethods i next close limit stop more) methodEffects) t v i

def getterMethods (i getter : ObjectId) (done : Bool) : Actions :=
  ⟨fun h id => id == getter || match (data h).methods.lookup id with
     | some .advance => true
     | _ => false,
   fun fn self args h => do
     guard (decide (self = .object i) && args.isEmpty)
     if fn = getter then getNext h else counted done h⟩

def getter (v : Datum) (reads start : Number) (d : Bool) : Option Ready := do
  let h := counter (counter initial "nextGets" reads) "count" start
  let (getId,t) := h.allocate func
  let (i,t) := t.allocate {prototype := some root,properties :=
    [(nextKey,.accessor (some getId) none true true)]}
  fromArray (getterMethods i getId d) t v i
end JsProof.Test262.IteratorNested
