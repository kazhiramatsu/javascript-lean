import Test262ArrayHasVisits

/-!
Reconstruct the full preparation from a positive literal length,
a method resolution and the successful size write. The search
window always uses the length read before the user method ran.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open ArrayHost (methodName methodRef)

def Program.query (p : Program) :=
  ArraySearch.requestQuery (ops p) p.request source p.input.length
    (some (ArraySearch.truncate p.offset))

def valid (h : Memory) (i : ObjectId) (k : Key) (v : V) := decide (Indexed.read h i k = some v)

def resolved (p : Program) (h : Memory) :=
  valid h arrayCtor (key "prototype") (.object arrayProto) &&
    valid h arrayProto (key (methodName p.method)) (.object (methodRef p.method)) &&
    valid h (methodRef p.method) (key "call") (.object ArrayPrepare.callId)

def Program.run (p : Program) : Option (Memory × Memory × Trail Events) := do
  guard (decide (0 < p.input.length ∧ p.input.length ≤ Arrays.maxLength))
  let h ← p.setup
  guard (resolved p h)
  let t ← clear h
  guard (valid t source lengthKey (num 0) && decide (t.extra = []))
  let tr ← p.query.scan t 0 p.input.length
  guard (decide (tr.result = .normal none ∧ tr.keys.length = p.input.length))
  return (h,t,tr)

variable {p : Program} {h t : Memory} {tr : Trail Events}

theorem initial_length (ready : p.setup = some h) :
    (ops p).get h source lengthKey = some (.normal (num p.input.length),h) := by
  have known := (separate p ready).1
  change readLength h source lengthKey = _
  rw [readLength]
  dsimp only [Bind.bind,Option.bind]
  rw [known]
  rfl

theorem captured (size : 0 < p.input.length ∧ p.input.length ≤ Arrays.maxLength)
    (ready : p.setup = some h) (wrote : clear h = some t) :
    ArraySearch.prepare (ops p) h p.request = some (.normal p.query,t) := by
  have measured : (ops p).convert h (num p.input.length) =
      some (.normal (ArraySearch.truncate (.ofNat p.input.length)),h) := rfl
  have eq := ArraySearch.captured (r:=p.request) (h:=h) rfl (initial_length ready) measured
  rw [eq,ArraySearch.length_nat (Nat.le_trans size.2 (by decide))]
  unfold Program.query
  cases len : p.input.length with
  | zero => rw [len] at size;cases size.1
  | succ =>
    exact ArraySearch.started_iff.mpr (.converted rfl (conversion ready wrote))

theorem traced (small : p.input.length ≤ Arrays.maxLength)
    (walk : Visits p.query t 0 tr) (miss : tr.result = .normal none) :
    Trace t tr.keys tr.heap := by
  have cap : p.query.window.length ≤ Arrays.maxLength := by
    unfold Program.query ArraySearch.requestQuery
    dsimp only
    rw [ArraySearch.window_length];exact small
  exact visits (p:=p) rfl cap walk miss
end JsProof.Test262.ArrayHas
