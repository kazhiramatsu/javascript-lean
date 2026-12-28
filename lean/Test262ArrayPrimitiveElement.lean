import Test262ArrayPrimitiveConversion

/-!
Array assignment requires the data creation branch. A search through
the prototype chain excludes a setter, an inherited read-only property
and the distinguished length key. The integer index rule then updates
the own length descriptor only where required.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Arrays

def fresh := Arrays.build (some arrayProto) 0 []

def write (v : V) (name : Text) (h : Memory) : Option Answer := do
  let k := Key.string name
  guard (decide (h.node receiver = some fresh))
  guard (decide (Objects.search h receiver k h.nodes.length = some none))
  let (yes,next) := writeElement fresh 0 true k v
  guard yes
  return (.normal v,h.setNode receiver next)

def Written (v : V) (name : Text) (h : Memory) (out : Answer) :=
  h.node receiver = some fresh ∧
  Search h receiver (.string name) h.nodes.length none ∧
  ∃ o, writeElement fresh 0 true (.string name) v = (true,o) ∧
    out = (.normal v,h.setNode receiver o)

variable {m : Methods} {v : V} {s : Text} {h u : Memory} {out : Answer}

theorem write_iff : write v s h = some out ↔ Written v s h out := by
  constructor
  · intro ok
    obtain ⟨_,a,rest⟩ := unpack ok
    obtain ⟨_,b,rest⟩ := unpack rest
    cases step : writeElement fresh 0 true (.string s) v with
    | mk allowed o =>
      rw [step] at rest
      obtain ⟨_,c,reported⟩ := unpack rest
      have yes : allowed = true := guarded c
      cases reported
      exact ⟨of_decide_eq_true (guarded a),search_iff.mpr (of_decide_eq_true (guarded b)),
        o,by rw [step,yes],rfl⟩
  · rintro ⟨x,path,o,ok,rfl⟩
    rw [write]
    dsimp only
    rw [x,search_iff.mp path,ok]
    rfl

theorem Written.created {o} (done : Written v s h (.normal v,u))
    (node : u.node receiver = some o) :
    writeElement fresh 0 true (.string s) v = (true,o) := by
  obtain ⟨before,_,a,valid,eq⟩ := done
  cases eq
  rw [Heap.node_setNode before] at node
  cases node
  exact valid

def put (m : Methods) (v : V) : Option Answer :=
  Outcome.after (Objects.Strings.toText (ops m).numbers (initial m) (.object objectId)) (write v)

def Put (m : Methods) (v : V) := Outcome.Follows (ComputedKey m) (Written v)

theorem put_iff : put m v = some out ↔ Put m v out :=
  Outcome.after_iff (fun _ => Objects.Strings.coerce_iff) (fun _ _ => write_iff)

def read (name : Text) (h : Memory) :=
  Objects.get ArraySize.inert h receiver (.string name) (.object receiver) h.nodes.length

def ReadAt (name : Text) (h : Memory) :=
  Get ArraySize.inert h receiver (.string name) (.object receiver) h.nodes.length

def fetch (m : Methods) : Option Answer :=
  Outcome.after (Objects.Strings.toText (ops m).numbers (initial m) (.object objectId)) read

def Fetched (m : Methods) := Outcome.Follows (ComputedKey m) ReadAt

theorem fetch_iff : fetch m = some out ↔ Fetched m out :=
  Outcome.after_iff (fun _ => Objects.Strings.coerce_iff) (fun _ _ => get_iff.symm)

theorem stopped {e} (failed : ComputedKey m (.throwValue e,h)) (rhs : V) :
    fetch m = some (.throwValue e,h) ∧ put m rhs = some (.throwValue e,h) :=
  ⟨fetch_iff.mpr (.thrown failed),put_iff.mpr (.thrown failed)⟩
end JsProof.Test262.ArrayPrimitive
