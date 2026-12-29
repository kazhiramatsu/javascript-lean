import Test262TypedWithRead

/-!
Conversions run through ToPrimitive with real object-property lookup.
The order trace includes each receiver and argument list. MyError and
the forbidden second callback have distinct function and prototype IDs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)

open TypedSearch (Data physical)
open TypedSameType (Independent)

abbrev Event := ObjectId × V × List V
abbrev Memory := Heap (List Event)

def methods (fn : ObjectId) : Object :=
  ({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object fn))

def start : Memory :=
  ⟨[{}, {}, {}, methods 1, methods 2, {}, {}],[]⟩

def raised (h : Memory) (fn : ObjectId) (self : V) (args : List V) :=
  let data : Object := {prototype:=some (if fn = 1 then 5 else 6)}
  ({h with extra:=(fn,self,args)::h.extra} : Memory).allocate data

def raiseValue : Calls (List Event) := fun fn self args h =>
  let (id,t) := raised h fn self args
  (.throwValue (.object id),t)

def record (h : Memory) (fn : Nat) (self : V) (args : List V) : Memory :=
  {h with extra:=(fn,self,args)::h.extra}

def invoke (m : Mode) : Calls (List Event) := fun fn self args h =>
  match m with
  | .order => (.normal (num 0),record h fn self args)
  | .abrupt => raiseValue fn self args h
  | .plain => (.typeError,h)

def coerce (m : Mode) : Conversion.Operations (List Event) where
  get h i k := get (invoke m) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 1 ∨ v = .object 2)
  call h v self args := do
    let .object i := v | none
    return invoke m i self args h

def machine (m : Mode) (size : Option Nat) :=
  TypedRange.operations (fun _ => size) (coerce m) false

def advance (m : Mode) (h : Memory) : Memory :=
  match m with
  | .plain => h
  | .order => record (record h 1 (.object 3) []) 2 (.object 4) []
  | .abrupt => (raised h 1 (.object 3) []).2

def log (t : Memory) := t.extra.reverse.map fun evt =>
  if evt.1 = 1 then str "index" else str "value"

theorem order_log : log (advance .order start) = [str "index",str "value"] := rfl

theorem index_first (n : Nat) :
    (machine .order (some n)).number start (.object 3) =
      some (.normal .posZero,record start 1 (.object 3) []) := rfl

theorem replacement_second (n : Nat) :
    (machine .order (some n)).scalar (record start 1 (.object 3) []) (.object 4) =
      some (.normal (.number .posZero),advance .order start) := rfl

theorem myError (h : Memory) :
    h.node h.nodes.length = none ∧
    (advance .abrupt h).node h.nodes.length = some {prototype:=some 5} ∧
    (advance .abrupt h).extra = (1,.object 3,[])::h.extra :=
  ⟨h.allocate_fresh {prototype:=some 5},
    (record h 1 (.object 3) []).node_allocate {prototype:=some 5},rfl⟩

theorem untouched (n : Nat) :
    Checked (machine .abrupt (some n)) start (.object 3) (.object 4)
      (.throwValue (.object start.nodes.length),advance .abrupt start) :=
  TypedArrays.Replacement.offset_threw (n:=n) rfl rfl

theorem value_first (n : Nat) (x : Number) :
    Checked (machine .abrupt (some n)) start (.primitive (.number x)) (.object 3)
      (.throwValue (.object start.nodes.length),advance .abrupt start) :=
  TypedArrays.Replacement.value_threw (n:=n) (x:=x) (t:=start) rfl rfl rfl

def normalized (raw ys : Column) :=
  (Family.numeric.elements true).all (fun e => decide (normalize e raw = some ys))

def answer (m : Mode) (xs : Column) (h : Memory) (c : Call) : Bool :=
  match plan (machine m (some xs.length)) h c.offset c.value with
  | some (.normal (.copy n k v),t) =>
    match c.result with
    | some ys =>
      decide (m ≠ .abrupt ∧ t = advance m h ∧ n = xs.length) &&
        normalized (input xs k v 0 n) ys
    | none => false
  | some (.throwValue err,t) =>
    decide (m = .abrupt ∧ c.result = none ∧ err = .object h.nodes.length ∧ t = advance m h)
  | _ => false

def schedule (m : Mode) (xs : Column) : Memory → List Call → Bool
  | _,[] => true
  | h,c::cs => answer m xs h c && schedule m xs (advance m h) cs
end JsProof.Test262.TypedWith
