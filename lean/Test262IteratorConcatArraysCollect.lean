import Test262IteratorConcatArraysRead

/-!
Iterator spread and Array.from use the same acquisition and request
mechanisms. For automatic consumption we check that no inputs remain
unopened after the first output. This permits a single live input or
a list of empty inputs. The separate counted loop retains any suffix.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatArrays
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
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)

def pending (s : Session) (h : Memory) : Session :=
  match h.extra.phase with
  | .suspendedStart => s
  | _ => {s with pending := []}

def forward (a : Actions) (s : Session) (h : Memory) (self : V) (args : List V) : Option Response := do
  guard (decide (self = .object s.id) && args.isEmpty)
  let (next,out) ← ask a (pending s h) h .next
  guard next.pending.isEmpty
  return out

theorem forwarded {a s h self args out} (ok : forward a s h self args = some out) :
    self = .object s.id ∧ args = [] ∧
      ∃ t, IteratorConcat.Asked a (pending s h) h .next t out ∧ t.pending = [] := by
  obtain ⟨_,yes,rest⟩ := unpack ok
  obtain ⟨⟨t,r⟩,ran,rest⟩ := unpack rest
  obtain ⟨_,done,eq⟩ := unpack rest
  cases eq
  obtain ⟨owner,empty⟩ := Bool.and_eq_true_iff.mp (guarded yes)
  exact ⟨of_decide_eq_true owner,List.isEmpty_iff.mp empty,t,IteratorConcat.asked ran,
    List.isEmpty_iff.mp (guarded done)⟩

def hooks (a : Actions) (s : Session) : Hooks Cell :=
  ⟨fun id self args h =>
    if id = IteratorTrace.nextFn then completed h (forward a s h self args)
    else (core a).call id self args h,(core a).callable⟩

theorem forwarded_call {a s h self args} (valid : (data ((hooks a s).call
    IteratorTrace.nextFn self args h).2).invalid = false) :
    forward a s h self args = some ((hooks a s).call IteratorTrace.nextFn self args h) :=
  complete_ok valid

def ops (calls : Hooks Cell) (i : ObjectId) :=
  Iteration.operations calls true i Symbols.Constant.iterator.id

def spread (calls : Hooks Cell) (h : Memory) (i : ObjectId) : Option (List V × Memory) := do
  let ⟨.exhausted,t,xs⟩ ← Spread.expand (ops calls i) h 32 | none
  guard (!(data t).invalid)
  return (xs,t)

theorem expanded {calls h i xs t} (ok : spread calls h i = some (xs,t)) :
    Spread.Expands (ops calls i) h ⟨.exhausted,t,xs⟩ ∧ (data t).invalid = false := by
  obtain ⟨⟨exit,u,vs⟩,ran,rest⟩ := unpack ok
  cases exit with
  | exhausted =>
    obtain ⟨_,yes,eq⟩ := unpack rest
    cases eq
    exact ⟨Spread.expand_sound ran,IteratorTrace.false_of_guard yes⟩
  | _ => cases rest

def arrayFrom (a : Actions) (s : Session) (h : Memory) : Option Memory := do
  let (fn,t) ← IteratorBox.Driver.method a h s.id (.object s.id)
  let (id,u) := t.allocate IteratorStream.fresh
  let (r,b) ← IteratorBox.Driver.openRecord a u (.object s.id) fn
  let z ← Iteration.Collect.fill (hooks a s) r id 24 b 0
  guard (!(data z).invalid)
  return z

theorem filled {a s h z} (ok : arrayFrom a s h = some z) :
    ∃ fn t id u r b n,
      IteratorBox.Driver.method a h s.id (.object s.id) = some (fn,t) ∧
      t.allocate IteratorStream.fresh = (id,u) ∧
      IteratorBox.Driver.openRecord a u (.object s.id) fn = some (r,b) ∧ n ≤ 24 ∧
      Iteration.Collect.Fills (hooks a s) r id b 0 n z ∧ (data z).invalid = false := by
  obtain ⟨⟨fn,t⟩,read,rest⟩ := unpack ok
  obtain ⟨⟨r,b⟩,started,rest⟩ := unpack rest
  obtain ⟨u,ran,rest⟩ := unpack rest
  obtain ⟨_,valid,eq⟩ := unpack rest
  cases eq
  obtain ⟨n,le,steps⟩ := Iteration.Collect.fill_iff.mp ran
  exact ⟨_,_,_,_,_,_,_,read,rfl,started,le,steps,IteratorTrace.false_of_guard valid⟩
end JsProof.Test262.IteratorConcatArrays
