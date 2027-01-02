import JModelArrayLengthEffects
import Test262ArrayIteratorStart
import FlowClassLineage
import FlowObjectAccept

/-!
The producer of an Array iterator allocates the source before resolving
Symbol.iterator. Use the dynamically read key, check the called identity
and pass the original source through receiver coercion. The allocation
of the iterator is the only subsequent write. No next call is issued.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIteratorVM
open Objects Test262
open Test262.ArrayIterator (Context Created)
open Test262.StringScripts (World getter proto)
open Test262.PrimitiveHome (key)
open ArrayLengthVM (fire Read read_iff)
open Flow.Linear (Code machine effect fetch insist)
open Flow.ObjectEffect (normal normal_iff)
open Flow (Runs)
variable {ctx : Context} {a i : ObjectId} {h t : World} {k : Key}
  {n : Nat} {v : Objects.Value}

def allocate (o : Object) : Code World ObjectId :=
  .read fun h => .write (h.allocate o).2 (.done (h.allocate o).1)

def load (i : ObjectId) (k : Key) (n : Nat) :=
  Flow.OrdinaryAccess.get (fire getter) i k (.object i) n

theorem loaded (r : Get getter h i k (.object i) n (.normal v,t)) :
    Runs machine (load i k n) h (.normal v) t :=
  Flow.VM.execution_iff.mp (read_iff.mpr r)

def receive (ctx : Context) (a : ObjectId) : Code World ObjectId :=
  normal (Flow.PrototypeGraph.coerce StringCreation.boxes (.object a)) fun i =>
    insist (decide (i = a)) (allocate (proto ctx.owner))

def obtainValues (ctx : Context) (a : ObjectId) : Code World ObjectId :=
  normal (load ctx.kind.globalId (key "Symbol") 3) fun
    | .object symbol =>
      normal (load symbol (key "iterator") 3) fun
        | .symbol code =>
          normal (load a (.symbol code) 2) fun
            | .object fn => insist (decide (fn = ctx.valuesId)) (receive ctx a)
            | _ => .blocked "expected the values method"
        | _ => .blocked "expected the iterator symbol"
    | _ => .blocked "expected the Symbol object"

def start (ctx : Context) : Code World ObjectId :=
  fetch (Arrays.literal (some 1) []) fun o => (allocate o).bind (obtainValues ctx)

theorem receive_run (ok : Created ctx) :
    Runs machine (receive ctx ctx.array.1) ctx.array.2 ctx.iterator.1 ctx.heap := by
  apply normal_iff.mpr
  refine ⟨ctx.array.1,ctx.array.2,Flow.Linear.runs_iff.mpr ?_,?_⟩
  · rw [Flow.PrototypeGraph.coerce_effect]
    exact ok.coerced
  · rw [insist,ite_eq_left (decide_eq_true rfl)]
    exact Flow.Linear.runs_iff.mpr rfl

theorem invoked (ok : Created ctx) :
    Runs machine (obtainValues ctx ctx.array.1) ctx.array.2 ctx.iterator.1 ctx.heap := by
  apply normal_iff.mpr
  refine ⟨_,_,loaded ok.symbol,?_⟩
  apply normal_iff.mpr
  refine ⟨_,_,loaded ok.keyValue,?_⟩
  apply normal_iff.mpr
  refine ⟨_,_,loaded ok.method,?_⟩
  dsimp only
  rw [insist,ite_eq_left (decide_eq_true rfl)]
  exact receive_run ok

def Entry (ctx : Context) (i : ObjectId) (h : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (start ctx) ctx.world)
    (Flow.VM.start (.done i) h)

theorem entered (ok : Created ctx) : Entry ctx ctx.iterator.1 ctx.heap := by
  apply Flow.VM.execution_iff.mpr
  rw [start,ok.source,fetch,Flow.Runs.bind_iff]
  exact ⟨ctx.array.1,ctx.array.2,Flow.Linear.runs_iff.mpr rfl,invoked ok⟩

theorem entry_iff : Entry ctx i h ↔ Created ctx ∧ i = ctx.iterator.1 ∧ h = ctx.heap := by
  constructor
  · intro run
    have ok := ArrayIterator.created ctx
    have eq := Option.some.inj ((Flow.Linear.trace_iff.mp run).symm.trans
      (Flow.Linear.trace_iff.mp (entered ok)))
    exact ⟨ok,Prod.mk.inj eq⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact entered ok

theorem phases (run : Entry ctx i h) :
    ctx.world.node ctx.array.1 = none ∧
    ctx.array.2.node ctx.array.1 = some ArrayIterator.empty ∧
    Read getter ctx.array.2 ctx.array.1 IteratorObjects.iteratorKey (.object ctx.array.1) 2
      (.normal (.object ctx.valuesId),ctx.array.2) ∧
    ctx.array.2.node i = none ∧ i ≠ ctx.array.1 ∧
    h.node i = some (proto ctx.owner) ∧ i ≠ ctx.owner ∧
    h.node ctx.owner = some ctx.holder := by
  obtain ⟨ok,rfl,rfl⟩ := entry_iff.mp run
  refine ⟨ok.fresh,ok.stored,read_iff.mpr ok.method,ok.newIdentity,?_,ok.generator,?_,ok.holder⟩
  · intro same
    have stored := ok.stored
    rw [← same] at stored
    cases ok.newIdentity.symm.trans stored
  · intro same
    have holder := ok.holder
    rw [← same] at holder
    have neq := congrArg Object.properties (Option.some.inj (ok.generator.symm.trans holder))
    cases neq

end JsProof.JSCert.Registered.ArrayIteratorVM
