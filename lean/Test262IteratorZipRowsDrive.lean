import Test262IteratorZipRowsCalls

/-!
Two consumers of the same zip helper. Direct requests use ordinary
method lookup and iterative resume. Array.from follows its own load,
construction, pull, creation and final length machine on the same heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

structure Ready where
  heap : Memory
  source : ObjectId
  helper : ObjectId
  format : Zip.Format
  lanes : List Zip.Lane

def start (input : Input) : Option Ready := do
  let m := IteratorZip.method input.keyed
  guard (Indexed.read initial ctor (key m.key) = some (.object m.id))
  let (src,h) ← build initial input
  let (.normal cfg,t) ← Zip.configure hooks h (.object src) .undef | none
  guard (cfg.mode = .shortest)
  let (format,xs,u) ← if input.keyed then do
    let (.normal (ks,xs),u) ← Zip.keyedLanes hooks (Zip.ordinary hooks) symbol cfg t | none
    some (Zip.Format.keyed ks,xs,u)
  else do
    let (.normal xs,u) ← Zip.arrayLanes hooks symbol 24 cfg t | none
    some (Zip.Format.array arrayProto,xs,u)
  let (id,u) := u.allocate {prototype := some helperProto}
  return ⟨u,src,id,format,xs⟩

def machine (fmt : Zip.Format) : Zip.Machine State := ⟨hooks,0,.shortest,fmt⟩

def context (r : Ready) : Zip.Consumer.Context State :=
  ⟨machine r.format,r.helper,iteratorMethod,requestFn .next,requestFn .leave,symbol,
    arrayConstructor,arrayProto⟩

structure Snapshot where
  heap : Memory
  source : ObjectId
  rows : List ObjectId
  pending : Option Ready := none

def load (h : Memory) (array : ObjectId) (k : Nat) : Nat → Option (List ObjectId)
  | 0 => some []
  | n+1 => do
    let .object row ← Indexed.read h array (indexKey k) | none
    return row :: (← load h array (k+1) n)

def report (src : ObjectId) (out : ArrayFrom.End (Zip.Consumer.Frame State)) :
    Option Snapshot := do
  let .complete := out.phase | none
  let .normal (.object i) := out.status | none
  let h := Zip.Consumer.project out.heap
  let n ← Indexed.size h i
  guard (decide (n ≤ 20))
  return ⟨h,src,← load h i 0 n,none⟩

def collect (r : Ready) : Option Snapshot := do
  let out ← Zip.Consumer.copy (context r) 100 r.heap r.lanes
  report r.source out

def direct (r : Ready) : Option (Option ObjectId × Ready) := do
  guard (Indexed.read r.heap r.helper nextKey = some (.object (requestFn .next)))
  let result ← Zip.resume (machine r.format) r.lanes r.heap .next
  let .normal (.object pair) := result.answer.1 | none
  let t := result.answer.2
  let .primitive (.flag done) ← Indexed.read t pair IteratorResult.doneKey | none
  let v ← Indexed.read t pair IteratorResult.valueKey
  let current := {r with heap := t,lanes := result.lanes}
  if done then
    guard (v = .undef)
    return (none,current)
  let .object row := v | none
  return (some row,current)

def pulls (finish : Bool) : Nat → Ready → Option Snapshot
  | 0,r => some ⟨r.heap,r.source,[],if finish then some r else none⟩
  | n+1,r => do
    let (some i,t) ← direct r | none
    let snap ← pulls finish n t
    return {snap with rows := i::snap.rows}

def drive (r : Ready) : Control → Option Snapshot
  | .create => some ⟨r.heap,r.source,[],none⟩
  | .next count done => pulls done count r
  | .collect => collect r

def Observed (r : Ready) (x : Snapshot) : Prop :=
  ∃ out, ArrayFrom.Runs (Zip.Consumer.args (context r)) (Zip.Consumer.ops (context r))
    (Zip.Consumer.expand r.heap r.lanes) .start out ∧ out.heap.extra.invalid = false ∧
    report r.source out = some x

theorem collected {r x} (ok : drive r .collect = some x) : Observed r x := by
  obtain ⟨out,col,done⟩ := unpack ok
  obtain ⟨run,safe⟩ := Zip.Consumer.copied col
  exact ⟨out,run,safe,done⟩

theorem requested {r o next} (ok : direct r = some (o,next)) :
    ∃ result, Zip.Resumed (machine r.format) r.lanes r.heap .next result ∧
      result.answer.2 = next.heap ∧ result.lanes = next.lanes := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨result,ran,ok⟩ := unpack rest
  refine ⟨_,Zip.resume_iff.mp ran,?_⟩
  cases result with
  | mk pair lanes =>
    obtain ⟨status,u⟩ := pair
    cases status with
    | throwValue | typeError => cases ok
    | normal v =>
      cases v with
      | primitive | symbol => cases ok
      | object i =>
        obtain ⟨d,_,ok⟩ := unpack ok
        cases d with
        | primitive d =>
          cases d with
          | flag done =>
            obtain ⟨v,_,ok⟩ := unpack ok
            cases done with
            | false => cases v <;> cases ok; exact ⟨rfl,rfl⟩
            | true => obtain ⟨_,_,ok⟩ := unpack ok; cases ok; exact ⟨rfl,rfl⟩
          | _ => cases ok
        | _ => cases ok

end JsProof.Test262.IteratorZipRows
