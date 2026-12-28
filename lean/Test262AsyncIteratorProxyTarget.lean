import Test262AsyncIteratorProxyRead

/-!
The constructor allocates a default this and a rest array, writes the
banner before creating the proxy, and returns the replacement object.
All calls target this live proxy with an ordinary null-prototype target.
Property names in the reachable domain obey the actual string-to-number
and number-to-string comparison in the formatter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn unit)
open Assignments (ascii)


open IteratorCells (everyIndex everyIndex_ok)
def label := ascii "A"

def property (obj : Text) (k : Key) : Option Text := do
  if k = lengthKey then return fieldLabel obj (ascii "length")
  let .string [n] := k | none
  guard (48 ≤ n ∧ n < 57)
  return obj ++ [91,n,93]

def event (h : Memory) (op : String) (obj : Text) (k : Key) : Option Memory := do
  let name ← property obj k
  Iteration.Append.push h logId [.primitive (.text (ascii op ++ [32] ++ name))]

theorem appended {h op obj k z} (ok : event h op obj k = some z) :
    ∃ name o n, property obj k = some name ∧ h.node logId = some o ∧
      Arrays.lengthOf o = some (n,true) ∧
      Iteration.Append.Executes h
        (ArrayEnds.insert logId n n [.primitive (.text (ascii op ++ [32] ++ name))]).script z := by
  obtain ⟨name,read,done⟩ := unpack ok
  obtain ⟨o,n,node,size,_,plan⟩ := Iteration.Append.plan done
  exact ⟨_,_,_,read,node,size,plan⟩

set_option maxHeartbeats 1200000 in
theorem spelling_test :
    everyIndex (fun i => decide (
      NumberText.canonical (.ofNat i) = .ofNat i ∧
      property label (indexKey i) = some (label ++ [91] ++ NumberText.digits i ++ [93]))) 9 = true := by
  kernel_rfl

theorem integer_case (i : Nat) (bound : i < 9) :
    (NumericText.toNumber (NumberText.digits i)).bind NumberText.render = some (NumberText.digits i) ∧
    property label (indexKey i) = some (label ++ [91] ++ NumberText.digits i ++ [93]) := by
  obtain ⟨same,printed⟩ := of_decide_eq_true (everyIndex_ok spelling_test i bound)
  have render := of_decide_eq_true
    (everyIndex_ok AsyncIteratorNames.index_digits i bound)
  rw [NumberText.roundtrip render,same]
  exact ⟨render,printed⟩

theorem length_case :
    (NumericText.toNumber (ascii "length")).bind NumberText.render = some (ascii "NaN") ∧
    ascii "NaN" ≠ ascii "length" ∧
    property label lengthKey = some (ascii "A.length") := by
  exact ⟨rfl,by decide,rfl⟩

structure Context where
  target : ObjectId
  handler : ObjectId
  proxy : ObjectId
  setFn : ObjectId
  defineFn : ObjectId

def wrap (h : Memory) : Context × Memory :=
  let (target,h) := h.allocate {}
  let (setFn,h) := h.allocate plain
  let (defineFn,h) := h.allocate plain
  let methods := (plain.put (key "set") (.fresh (.object setFn))).put
    (key "defineProperty") (.fresh (.object defineFn))
  let (handler,h) := h.allocate methods
  let (proxy,h) := h.allocate {}
  (⟨target,handler,proxy,setFn,defineFn⟩,h)

def build (h : Memory) (args : List V) (banner : Text) : Option (Context × Memory) := do
  let (_,t) := h.allocate plain
  let rest ← Arrays.literal (some arrayProto) (args.map some)
  let (_,u) := t.allocate rest
  let z ← Iteration.Append.push u logId [.primitive (.text banner)]
  return wrap z

theorem replacement {h args banner c z} (ok : build h args banner = some (c,z)) :
    ∃ rest t, Arrays.literal (some arrayProto) (args.map some) = some rest ∧
      Iteration.Append.push ((h.allocate plain).2.allocate rest).2 logId
        [.primitive (.text banner)] = some t ∧ wrap t = (c,z) := by
  obtain ⟨r,make,ok⟩ := unpack ok
  obtain ⟨t,log,ran⟩ := unpack ok
  exact ⟨_,_,make,log,Option.some.inj ran⟩

def methodKey : Proxies.Method → Option Key
  | .read => some (key "get")
  | .write => some (key "set")
  | .define => some (key "defineProperty")
  | _ => none

def lookup (c : Context) (h : Memory) (handler : ObjectId) (op : Proxies.Method) :
    Outcome State (Option ObjectId) :=
  if handler = c.handler then
    match (methodKey op).bind (Indexed.read h handler) with
    | some (.object i) => (.normal (some i),h)
    | some (.primitive .undef) => (.normal none,h)
    | _ => (.typeError,h)
  else (.typeError,h)

theorem lookup_get {c h handler op f t} (ok : lookup c h handler op = (.normal (some f),t)) :
    handler = c.handler ∧ t = h ∧ ∃ k, methodKey op = some k ∧
      ∀ call, Get call h handler k (.object handler) h.nodes.length (.normal (.object f),h) := by
  unfold lookup at ok
  split at ok
  · next same =>
    cases hit : (methodKey op).bind (Indexed.read h handler) with
    | none => rw [hit] at ok;cases ok
    | some v =>
      rw [hit] at ok
      cases v with
      | symbol => cases ok
      | primitive x => cases x <;> cases ok
      | object i =>
        cases ok
        obtain ⟨k,path,read⟩ := unpack hit
        exact ⟨same,rfl,_,path,Indexed.get_data read⟩
  · cases ok
end JsProof.Test262.AsyncIteratorProxy
