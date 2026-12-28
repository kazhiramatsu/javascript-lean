import Test262ArrayOfRealm
import ObjectIntegrityOrdinary

/-!
Array construction and user constructor bodies for Array.of. The
argument list to Construct has exactly one numeric value. A returned
proxy replaces the provisional receiver. Ordinary property definitions
still run the descriptor validation algorithm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open IteratorBuild.Read (small expected equal instanceOf)
open IteratorCopy.Read (endAssertion endObject define)
open Assign (lengthKey indexKey)
open ArrayOf (Site Ops End)
open Assignment.Closing (Hooks)
open IteratorBuild (plain customInstance constructor inherited)
open IteratorBuild.Id (root arrayProto customProto objectCtor arrayCtor ctor)
open Compound.ArithmeticNumber (sum)


open Properties (Fields)

def fixed : Fields := {configurable:=some false,writable:=some true,enumerable:=some true}

def accessor (setterId : Nat) : Fields := {setter:=some (some setterId)}

def bindField (h : Memory) (i : ObjectId) (k : Key) (fields : Fields) :
    Option (Outcome State ObjectId) := do
  let old ← h.node i
  let after ← Properties.define old k fields
  return (.normal i,h.setNode i after)

def replaceReceiver (h : Memory) : Outcome State ObjectId :=
  let (target,h) := h.allocate plain
  let (handler,h) := h.allocate (plain.put (key "defineProperty") (.fresh (.object trapId)))
  let (proxy,h) := h.allocate {}
  (.normal proxy,{h with extra:={h.extra with proxy:=some ⟨proxy,target,handler⟩}})

def body (b : Builder) (h : Memory) (i : ObjectId) (n : V) :
    Option (Outcome State ObjectId) := do
  match b with
  | .user => return (.normal i,h)
  | .count => return (.normal i,← note h (.object i) n)
  | .replace seed => bindField h i (indexKey 0) (.full (IteratorBuild.readonly seed))
  | .record => bindField h i lengthKey (accessor recordId)
  | .throwLength => bindField h i lengthKey (accessor lengthId)
  | .throwStart => return thrown .construct h
  | .throwIndex => return replaceReceiver h
  | .fixed => bindField h i (indexKey 0) fixed
  | .sealed =>
    let (.normal true,t) ← Integrity.ordinary.prevent h i | none
    return (.normal i,t)
  | _ => none

def user (b : Builder) (h : Memory) (c : V) (n : V) : Option (Outcome State ObjectId) := do
  let .object fn := c | none
  let proto ← Indexed.read h fn (key "prototype")
  guard (decide (proto = .object b.proto))
  let (i,t) := h.allocate {prototype:=some b.proto}
  body b t i n

def construct (b : Builder) (h : Memory) (c : V) (args : List V) :
    Option (Outcome State ObjectId) := do
  guard (decide (c = b.ctor))
  let [.primitive (.number x)] := args | none
  let n ← Arrays.asLength x
  guard (decide (ArrayFrom.index n = .primitive (.number x)))
  if c = .object arrayCtor then ArrayFrom.arrayTarget arrayProto h (some n)
  else user b h c (.primitive (.number x))

variable {h t : Memory} {i n : Nat} {out : Outcome State ObjectId} {b : Builder} {v : V}

theorem constructed_array (small : n ≤ Arrays.maxLength)
    (ok : construct .array h (.object arrayCtor) [ArrayFrom.index n] = some out) :
    let a := Arrays.build (some arrayProto) n []
    Arrays.Constructs (some arrayProto) [ArrayFrom.index n] (some a) ∧
      out = (.normal (h.allocate a).1,(h.allocate a).2) := by
  change (do
    let m ← Arrays.asLength (.ofNat n)
    guard (decide (ArrayFrom.index m = ArrayFrom.index n))
    ArrayFrom.arrayTarget arrayProto h (some m)) = _ at ok
  obtain ⟨m,got,more⟩ := unpack ok
  cases Option.some.inj (got.symm.trans (Arrays.asLength_natural small))
  obtain ⟨_,_,done⟩ := unpack more
  exact ArrayFrom.array_built done

theorem allocated (ok : user b h (.object i) v = some out) :
    (∀ call, Get call h i (key "prototype") (.object i) h.nodes.length
      (.normal (.object b.proto),h)) ∧
    ∃ j u, h.allocate {prototype:=some b.proto} = (j,u) ∧ h.node j = none ∧
      u.node j = some {prototype:=some b.proto} ∧ body b u j v = some out := by
  obtain ⟨r,found,more⟩ := unpack ok
  obtain ⟨_,equal,called⟩ := unpack more
  cases of_decide_eq_true (guarded equal)
  exact ⟨Indexed.get_data found,_,_,rfl,h.allocate_fresh {prototype:=some b.proto},
    h.node_allocate {prototype:=some b.proto},called⟩

theorem defined {k d} (ok : bindField h i k d = some out) :
    ∃ old after, h.node i = some old ∧ Properties.Applied old k d after ∧
      out = (.normal i,h.setNode i after) := by
  obtain ⟨o,found,more⟩ := unpack ok
  obtain ⟨after,updated,eq⟩ := unpack more
  cases eq
  exact ⟨o,after,found,Properties.define_iff.mp updated,rfl⟩

theorem counted (ok : body .count h i v = some (.normal i,t)) :
    sum h.extra.hits (.ofNat 1) = some t.extra.hits ∧ t.extra.observed = v ∧
      t.extra.receiver = .object i := by
  obtain ⟨u,added,eq⟩ := unpack ok
  cases eq
  obtain ⟨z,incr,eq⟩ := unpack added
  cases eq
  exact ⟨incr,rfl,rfl⟩

theorem fixed_impossible (x : V) :
    let before : Object := {prototype:=some secondProto}
    let after := before.put (indexKey 0) (.data .undef true true false)
    Properties.Applied before (indexKey 0) fixed after ∧
      ¬ ∃ o, Properties.Applied after (indexKey 0) (.full (.fresh x)) o := by
  refine ⟨Properties.define_iff.mp rfl,Properties.rejected_iff.mp ?_⟩
  rfl
end JsProof.Test262.ArrayOf
