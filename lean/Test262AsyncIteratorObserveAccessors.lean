import Test262AsyncIteratorObserveRead

/-!
Install the getters and setters defined by observeProperty. The
setter identity is reserved but cannot be called by this reader.
Pushing an event uses the shared dense array edit plan, including
the independent final length write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey World Ready Route)
open AsyncFromSync (Payload)
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

abbrev Response := Outcome State V
def freshLog := Arrays.build (some arrayProto) 0 []
def logId := control
def bagId := IteratorCells.Id.global
def holder := IteratorCells.Id.repeated
def generatorId := IteratorCells.Id.expected

def fieldLabel (label : Text) (field : Text) :=
  if label.isEmpty then field else label ++ [46] ++ field

def property (label : Text) (k : Key) : Option Text := do
  if k = asyncKey then return label ++ ascii "[Symbol.asyncIterator]"
  if k = iteratorKey then return ← IteratorObserver.property label k
  if k = lengthKey then return fieldLabel label (ascii "length")
  if k = Conversion.valueOfKey then return fieldLabel label (ascii "valueOf")
  let .string [n] := k | none
  guard (48 ≤ n ∧ n < 58)
  return label ++ [91,n,93]

def event (h : Memory) (op : String) (label : Text) (k : Key) : Option Memory := do
  let name ← property label k
  Iteration.Append.push h logId [.primitive (.text (ascii op ++ [32] ++ name))]

theorem pushed {h op label k z} (ok : event h op label k = some z) :
    ∃ name o n, property label k = some name ∧ h.node logId = some o ∧
      Arrays.lengthOf o = some (n,true) ∧
      Iteration.Append.Executes h
        (ArrayEnds.insert logId n n [.primitive (.text (ascii op ++ [32] ++ name))]).script z := by
  obtain ⟨name,read,done⟩ := unpack ok
  obtain ⟨o,n,node,size,_,plan⟩ := Iteration.Append.plan done
  exact ⟨_,_,_,read,node,size,plan⟩

def getterId (i : Nat) := 20 + i*2

def descriptors : Nat → Object → List Property → Object
  | _,o,[] => o
  | n,o,p::ps =>
    let f := getterId n
    let o := o.put p.field.key (.accessor (some f) (some (f+1)) false false)
    descriptors (n+1) o ps

def ordinary (ps : List Property) : Memory :=
  let r : Object := {prototype:=some holder}
  let proto := plain.put nextKey (.data (.object next) true false true)
  let h := IteratorCells.realm (descriptors 0 plain ps) freshLog r plain proto {}
  {h with nodes:=h.nodes ++ List.replicate (ps.length*2) plain}

def getter (ps : List Property) (fn : Nat) (receiver : V) (args : List V)
    (h : Memory) : Option Response := do
  guard (decide (receiver = .object source ∧ args = []))
  let i := (fn-20)/2
  guard (decide (fn = getterId i))
  let p ← (ps.drop i).head?
  return (.normal p.result.value,← event h "get" p.name p.field.key)

def orFail (h : Memory) : Option Response → Response
  | none => (.typeError,h)
  | some r => r

def accessors (ps : List Property) : Calls State :=
  fun fn v args h => orFail h (getter ps fn v args h)

theorem accessor {ps fn receiver args h x z}
    (ok : accessors ps fn receiver args h = (.normal x,z)) :
    receiver = .object source ∧ args = [] ∧
    ∃ i p, fn = getterId i ∧ (ps.drop i).head? = some p ∧ x = p.result.value ∧
      event h "get" p.name p.field.key = some z := by
  unfold accessors at ok
  cases hit : getter ps fn receiver args h with
  | none => rw [hit] at ok;cases ok
  | some out =>
    rw [hit] at ok
    cases ok
    obtain ⟨_,bound,hit⟩ := unpack hit
    obtain ⟨_,index,hit⟩ := unpack hit
    obtain ⟨p,atIndex,hit⟩ := unpack hit
    obtain ⟨t,emit,hit⟩ := unpack hit
    cases hit
    obtain ⟨self,empty⟩ := of_decide_eq_true (guarded bound)
    exact ⟨self,empty,_,p,of_decide_eq_true (guarded index),atIndex,rfl,emit⟩

def ordinaryRead (ps : List Property) (h : Memory) (k : Key) (v : V) :=
  Objects.get (accessors ps) h source k v h.nodes.length

theorem observed {ps h k x z} (ok : ordinaryRead ps h k (.object source) = some (.normal x,z)) :
    Get (accessors ps) h source k (.object source) h.nodes.length (.normal x,z) :=
  get_iff.mpr ok
end JsProof.Test262.AsyncIteratorObserve
