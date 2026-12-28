import ObjectIteratorConcat
import Test262IteratorInnerLevels

/-!
A separate realm for the static method introduced in ECMA-262 2026.
A Session stores the sole exposed helper's identity and unopened inputs.
The current inner record lives in the active generator phase field of
the heap. Scripts with interleaved use of different helpers are declined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcat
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

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

def concatId := IteratorFrom.initial.nodes.length
def tagKey := Key.symbol Symbols.Constant.toStringTag.id
def methodKey := key "concat"

def initial : Memory :=
  let root := IteratorFrom.initial.setNode iterCtor
    (IteratorShape.constructorObject.put methodKey (hidden concatId))
  let h := root.setNode helperProto
    (IteratorTrace.helperObject.put tagKey (.data (str "Iterator Helper") false false true))
  {h with nodes := h.nodes ++ [func]}

def installed (h : Memory) : Bool :=
  decide (staticRead h iterCtor methodKey = some (.object concatId))

theorem installed_slot : installed initial = true ∧ initial.node concatId = some func := ⟨rfl,rfl⟩

structure Session where
  id : ObjectId
  pending : List Iteration.Concat.Input

def begin (a : Actions) (h : Memory) (args : List V) : Option (Session × Memory) := do
  guard (installed h)
  let (.normal is,t) ← Iteration.Concat.prepare (core a) Symbols.Constant.iterator.id h args | none
  guard (!(data t).invalid)
  let (i,u) := t.allocate {prototype := some helperProto}
  return (⟨i,is⟩,phase u .suspendedStart)

theorem began {a h args s z} (ok : begin a h args = some (s,z)) :
    Get (core a).call h iterCtor methodKey (.object iterCtor) h.nodes.length
      (.normal (.object concatId),h) ∧
    ∃ t, Iteration.Concat.Prepared (core a) Symbols.Constant.iterator.id h args (.normal s.pending,t) ∧
      s.pending.map (fun i => Value.object i.receiver) = args ∧
      t.node s.id = none ∧ z.node s.id = some {prototype := some helperProto} ∧
      z.extra.phase = .suspendedStart ∧ data z = data t ∧ (data z).invalid = false := by
  obtain ⟨_,yes,rest⟩ := unpack ok
  obtain ⟨⟨exit,t⟩,prep,rest⟩ := unpack rest
  cases exit with
  | normal is =>
    obtain ⟨_,valid,eq⟩ := unpack rest
    cases eq
    have ran := Iteration.Concat.prepare_iff.mp prep
    exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded yes)) _,t,ran,
      Iteration.Concat.order ran,t.allocate_fresh {},t.node_allocate _,rfl,rfl,IteratorTrace.false_of_guard valid⟩
  | _ => cases rest

def ask (a : Actions) (s : Session) (h : Memory) (q : Request) : Option (Session × Response) := do
  guard (decide (staticRead h s.id (property q) = some (.object (byRequest q))))
  let (is,out) ← Iteration.Concat.resume (core a) root s.pending h q
  guard (!(data out.2).invalid)
  return (⟨s.id,is⟩,out)

def Asked (a : Actions) (s : Session) (h : Memory) (q : Request) (t : Session) (out : Response) :=
  Get (core a).call h s.id (property q) (.object s.id) h.nodes.length
    (.normal (.object (byRequest q)),h) ∧
    Iteration.Concat.Resumed (core a) root s.pending h q (t.pending,out) ∧
      t.id = s.id ∧ (data out.2).invalid = false

theorem asked {a s h q t out} (ok : ask a s h q = some (t,out)) : Asked a s h q t out := by
  obtain ⟨_,yes,rest⟩ := unpack ok
  obtain ⟨⟨is,r⟩,ran,rest⟩ := unpack rest
  obtain ⟨_,valid,eq⟩ := unpack rest
  cases eq
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded yes)) _,
    Iteration.Concat.resume_iff.mp ran,rfl,IteratorTrace.false_of_guard valid⟩

theorem after_return {a s h t out b q u r} (ok : Asked a s h .leave t out)
    (valid : h.extra.phase ≠ .executing) (again : Asked b t out.2 q u r) :
    u.pending = [] ∧ r.2.extra.phase = .completed ∧ data r.2 = data out.2 ∧
      ∃ i, r.1 = .normal (.object i) ∧ IteratorResult.Created out.2 root .undef true i r.2 :=
  Iteration.Concat.stopped (Iteration.Concat.closed ok.2.1 valid).2 again.2.1
end JsProof.Test262.IteratorConcat
