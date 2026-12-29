import Test262IteratorZipBasicSetup

/-!
Finite padding uses actual Array Iterator cursors. The generator's
next increments its captured variable before yielding and return
closes the live generator. The keyed alternative reads a Proxy which
splits the actual property name before constructing its string result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)

def cursor (h : Memory) (i : ObjectId) : Answer :=
  let (id,t) := h.allocate {prototype := some arrayIterProto}
  let c := (Indexed.start h i .value).cursor
  (.normal (.object id),{t with extra := {t.extra with cursor := some (id,c)}})

def arrayOps : Indexed.Ops State := Indexed.plain ⟨0,arrayProto⟩

def arrayNext (h : Memory) (i : ObjectId) : Option Answer := do
  let (id,c) ← h.extra.cursor
  guard (id = i)
  let (j,w) ← Indexed.next arrayOps ⟨h,c⟩
  return (.normal (.object j),{w.heap with extra := {w.heap.extra with cursor := some (i,w.cursor)}})

def install (h : Memory) (g : Generator) := {h with extra := {h.extra with generator := some g}}

def emit (h : Memory) (v : V) (done : Bool) : Answer :=
  let (obj,t) := IteratorResult.create h 0 v done
  (.normal (.object obj),t)

def advance (h : Memory) (g : Generator) : Option Answer := do
  guard (g.base ≤ 65535 ∧ g.index < 3)
  let t := install h {g with index := g.index+1}
  return emit t (num (g.base+g.index)) false

def callGenerator (h : Memory) (f i : ObjectId) : Option Answer := do
  let g ← h.extra.generator
  if f = methodId then
    guard (i = g.owner ∧ g.self = none)
    let (id,t) := h.allocate {prototype := some generatorProto}
    return (.normal (.object id),install t {g with self := some id})
  guard (g.self = some i ∧ g.closed = false)
  if f = advanceId then return ← advance h g
  guard (f = leaveId)
  return emit (install h {g with closed := true}) .undef true

theorem exact_yield (h : Memory) (g : Generator)
    (small : g.base ≤ 65535) (index : g.index < 3) :
    let t := install h {g with index := g.index+1}
    let value := g.base + g.index
    advance h g = some (emit t (num value) false) ∧
      (Number.ofNat value).finiteUnits = some (false,value * 2^1074) ∧
      (Number.ofNat (g.index+1)).finiteUnits = some (false,(g.index+1) * 2^1074) := by
  have bound : g.base + g.index ≤ 65535 + 3 :=
    Nat.add_le_add small (Nat.le_of_lt index)
  refine ⟨?_,Number.natural_exact (Nat.le_trans bound (by decide)),
    Number.natural_exact (Nat.le_trans (show g.index+1 ≤ 3 from index) (by decide))⟩
  rw [advance,guard,ite_eq_left ⟨small,index⟩]
  rfl

def call (f : ObjectId) (self : V) (args : List V) (h : Memory) : Answer :=
  match self,args with
  | .object i,[] =>
    if f = valuesId then cursor h i
    else if f = cursorNext then (arrayNext h i).getD (abort h)
    else (callGenerator h f i).getD (abort h)
  | _,_ => abort h

def hooks : Hooks State where
  call := call
  callable _ f := f == valuesId || f == cursorNext || f == methodId ||
    f == advanceId || f == leaveId

def splitOnce : Text → Option Text
  | [] => none
  | c::cs => if c = 95 then (if cs.contains 95 then none else some cs) else splitOnce cs

def trap (h : Memory) (f handler target : ObjectId) (k : Key) (self : V) : Option Answer := do
  let q ← h.extra.proxy
  guard (f = trapId ∧ handler = q.handler ∧ target = q.target ∧ self = .object q.self)
  let .string s := k | none
  let v := match splitOnce s with
    | none => Objects.Value.undef
    | some suffix => Objects.Value.primitive (.text (q.label ++ suffix))
  return (.normal v,h)

def api : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun h i =>
      match h.extra.proxy with
      | some q => if q.self = i then .live q.target q.handler else .ordinary
      | none => .ordinary
    lookup := fun h id m =>
      if m = .read && Indexed.read h id (key "get") = some (.object trapId) then
        (.normal (some trapId),h)
      else abort h
    read := fun h f handler target k self => (trap h f handler target k self).getD (abort h)}

def access : Zip.Access State :=
  {Zip.ordinary hooks with read := fun h i k => Proxies.get api call h i k (.object i)}

end JsProof.Test262.IteratorZipBasic
