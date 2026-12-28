import Test262IteratorCounterRead

/-!
Helper entry validates the actual callback and captures next through
GetIteratorDirect. For eager consumers the result includes the
fuel-independent execution derivation. The push callback passes both
the delivered value and its counter to a single ordered append.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCounter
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
open IteratorInner (extend mapActions)
open IteratorTrace (bump)

open IteratorBox.Driver (context core driver ask)

def prepare (a : Actions) (m : Method) (h : Memory) (i fn : ObjectId) :
    Option (Record × Memory) := do
  guard (decide (staticRead h i (key m.label) = some (.object m.id)))
  let (.normal (none,r),t) ← Iteration.Guard.enter (context a) .fixed .function h
    (.object fn) (.object i) | none
  guard (!(data t).invalid)
  return (r,t)

theorem prepared {a m h i fn r t} (ok : prepare a m h i fn = some (r,t)) :
    Get (core a).call h i (key m.label) (.object i) h.nodes.length (.normal (.object m.id),h) ∧
    Iteration.Guard.Entered (context a) .fixed .function h (.object fn) (.object i)
      (.normal (none,r),t) := by
  obtain ⟨_,read,rest⟩ := unpack ok
  obtain ⟨⟨exit,u⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal v =>
    cases v with
    | mk limit recd =>
      cases limit with
      | none =>
        obtain ⟨_,_,eq⟩ := unpack rest
        cases eq
        exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded read)) _,Iteration.Guard.enter_iff.mp ran⟩
      | some => cases rest
  | _ => cases rest

def consume (a : Actions) (r : Record) (h : Memory) (op : Iteration.Eager.Op) :
    Option (V × Memory) := do
  let (.normal (.value v),z) ← Iteration.Eager.drive (core a) r h ⟨op,0⟩ 24 | none
  guard (!(data z).invalid)
  return (v,z)

theorem consumed {a r h op v z} (ok : consume a r h op = some (v,z)) :
    (data z).invalid = false ∧ ∃ n, n ≤ 24 ∧ Iteration.Eager.Reaches (core a) r h ⟨op,0⟩ n
      (.normal (.value v),z) := by
  obtain ⟨⟨exit,t⟩,run,rest⟩ := unpack ok
  cases exit with
  | normal res =>
    cases res with
    | value v =>
      obtain ⟨_,safe,eq⟩ := unpack rest
      cases eq
      exact ⟨IteratorTrace.false_of_guard safe,Iteration.Eager.drive_iff.mp run⟩
    | _ => cases rest
  | _ => cases rest

def push (log : ObjectId) : IteratorInner.Mapper := fun h v n => do
  let t ← Iteration.Append.push h log [v,.primitive (.number n)]
  return (.normal .undef,t)

theorem pushed {log h v n out} (ok : push log h v n = some out) :
    out.1 = .normal .undef ∧ ∃ pos,
      Iteration.Append.Executes h
        (ArrayEnds.insert log pos pos [v,.primitive (.number n)]).script out.2 := by
  obtain ⟨t,ran,eq⟩ := unpack ok
  obtain ⟨_,_,_,_,_,plan⟩ := Iteration.Append.plan ran
  cases eq
  exact ⟨rfl,_,plan⟩

def effects (g : Source) (xs : List Datum) : Option Memory := do
  let (log,h) := IteratorFrom.initial.allocate IteratorStream.fresh
  let (.object i,t) ← IteratorStream.instantiate h g | none
  let (fn,u) := t.allocate func
  let a := mapActions fn (push log)
  let (r,z) ← prepare a .forEach u i fn
  let (.primitive .undef,b) ← consume a r z (.forEach fn) | none
  guard (decide (IteratorStream.readArray b log = some (xs.map Value.primitive)))
  return b

theorem logged {g xs z} (ok : effects g xs = some z) :
    ∃ log h i t fn u a r b,
      IteratorFrom.initial.allocate IteratorStream.fresh = (log,h) ∧
      IteratorStream.instantiate h g = some (.object i,t) ∧ t.allocate func = (fn,u) ∧
      a = mapActions fn (push log) ∧ prepare a .forEach u i fn = some (r,b) ∧
      consume a r b (.forEach fn) = some (.undef,z) ∧
      IteratorStream.readArray z log = some (xs.map Value.primitive) := by
  obtain ⟨⟨v,t⟩,made,rest⟩ := unpack ok
  cases v with
  | object i =>
    obtain ⟨⟨r,b⟩,started,rest⟩ := unpack rest
    obtain ⟨⟨out,k⟩,ran,rest⟩ := unpack rest
    cases out with
    | primitive d =>
      cases d with
      | undef =>
        obtain ⟨_,same,eq⟩ := unpack rest
        cases eq
        exact ⟨_,_,_,_,_,_,_,_,_,rfl,made,rfl,rfl,started,ran,of_decide_eq_true (guarded same)⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorCounter
