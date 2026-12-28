import Test262IteratorResumeCalls

/-!
Resolve the requested intrinsic, supply the concrete helper closure
and allocate the branded receiver only after validation and capture.
The flatMap inner object is a distinct input. A primitive argument
cannot be mistaken for a callable mapper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open Iteration.Guard (Need Limit Validated Entered)

def direct (h : Memory) (src : Underlying) : ObjectId × Memory :=
  match src.close with
  | none =>
    let (n,t) := insert h (.next (h.nodes.length+1) src.next)
    t.allocate {prototype := some root,properties := [(nextKey,.fresh (.object n))]}
  | some check =>
    let i := h.nodes.length+2
    let (n,t) := insert h (.next i src.next)
    let (r,t) := insert t (.close i check)
    t.allocate {prototype := some root,properties :=
      [(nextKey,.fresh (.object n)),(returnKey,.fresh (.object r))]}

def create (h : Memory) (s : Setup) : ObjectId × Memory :=
  match s.style with
  | .direct => direct h s.outer
  | .derived =>
    let (fn,t) := insert h (.next (h.nodes.length+2) s.outer.next)
    let (p,t) := t.allocate {prototype := some iterProto,properties := [(nextKey,hidden fn)]}
    t.allocate {prototype := some p}
  | .generator =>
    let i := h.nodes.length+3
    let (fn,t) := insert h (.next i s.outer.next)
    let (ret,t) := insert t (.stop i)
    let (p,t) := t.allocate {prototype := some iterProto,properties :=
      [(nextKey,hidden fn),(returnKey,hidden ret)]}
    t.allocate {prototype := some p}

def addInner (h : Memory) (src : Option Underlying) : Memory :=
  match src with
  | none => h
  | some obj =>
    let (i,t) := direct h obj
    save t {(data t) with inner := some i}

def argument (h : Memory) : Argument → V × Memory
  | .limit d => (.primitive d,h)
  | .callback code =>
    let (id,t) := insert h (.callback code)
    (.object id,t)

def required : Method → Need
  | .drop | .take => .limit
  | _ => .function

def operation (fn : V) (limit : Option Limit) : Method → Option Iteration.Helper.Op
  | .drop => limit.map .drop
  | .take => limit.map .take
  | .map => do
    let .object id := fn | none
    return .map id
  | .flatMap => do
    let .object id := fn | none
    return .flatMap id
  | .filter => do
    let .object id := fn | none
    return .filter id
  | _ => none

structure Inputs where
  heap : Memory
  receiver : ObjectId
  intrinsic : ObjectId
  arg : V

def inputs (s : Setup) : Inputs :=
  let (id,h) := create (initial s.style) s
  let h := addInner h s.inner
  let (arg,h) := argument h s.argument
  ⟨save h {(data h) with outer := some id},id,if s.style = .direct then iterProto else id,arg⟩

def Launches (s : Setup) (i : Inputs) (out : Iteration.Guard.Prepared (Iteration.Helper.Cell Registers)) :=
  Get call i.heap i.intrinsic (key s.method.label) (.object i.intrinsic) i.heap.nodes.length
    (.normal (.object s.method.id),i.heap) ∧
    Entered context .fixed (required s.method) i.heap i.arg (.object i.receiver) out

def launch (s : Setup) (i : Inputs) : Option (Iteration.Guard.Prepared (Iteration.Helper.Cell Registers)) := do
  guard (decide (staticRead i.heap i.intrinsic (key s.method.label) = some (.object s.method.id)))
  Iteration.Guard.enter context .fixed (required s.method) i.heap i.arg (.object i.receiver)

theorem launch_sound {s i out} (ok : launch s i = some out) : Launches s i out := by
  obtain ⟨_,hit,ran⟩ := unpack ok
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded hit)) call,
    Iteration.Guard.enter_iff.mp ran⟩

structure State where
  heap : Memory
  outer : Iteration.Record

def allocateHelper (h : Memory) (record : Iteration.Record) (op : Iteration.Helper.Op) : State :=
  let (id,t) := h.allocate {prototype := some helperProto}
  let h := save t {(data t) with helper := some id,cursor := some ⟨op,0⟩}
  ⟨Iteration.Helper.phase h .suspendedStart,record⟩

def prepare (s : Setup) : Option State := do
  let i := inputs s
  let (.normal (k,record),h) ← launch s i | none
  let op ← operation i.arg k s.method
  return allocateHelper h record op

def Prepared (s : Setup) (z : State) :=
  let i := inputs s
  ∃ k record h op, Launches s i (.normal (k,record),h) ∧
    operation i.arg k s.method = some op ∧ z = allocateHelper h record op

theorem prepare_sound {s z} (ok : prepare s = some z) : Prepared s z := by
  obtain ⟨⟨exit,h⟩,entry,rest⟩ := unpack ok
  cases exit with
  | normal pair =>
    obtain ⟨k,r⟩ := pair
    obtain ⟨op,chosen,eq⟩ := unpack rest
    cases eq
    exact ⟨_,_,_,_,launch_sound entry,chosen,rfl⟩
  | _ => cases rest

theorem Prepared.fresh {s z} (ok : Prepared s z) :
    z.heap.extra.phase = .suspendedStart ∧
    ∃ id, (data z.heap).helper = some id ∧ z.heap.node id = some {prototype := some helperProto} := by
  obtain ⟨_,_,h,_,_,_,rfl⟩ := ok
  exact ⟨rfl,_,rfl,h.node_allocate _⟩
end JsProof.Test262.IteratorResume
