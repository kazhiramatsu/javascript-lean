import Test262AsyncIteratorThisSyntax

/-!
Brand slots isolate the five primitive prototypes. An ordinary
async callback receives its supplied receiver in strict mode.
In sloppy mode every boxed primitive has a fresh heap identity,
including a freshly allocated exotic String object for text.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThis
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
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorConstruct (Active World Trace Event store ready pull write unit delivered)
open ArrayCallback (bindThis BindsThis)

open IteratorCells.Id (global)

inductive Brand where
  | text | number | bigint | boolean | symbol
  deriving DecidableEq

def brand : V → Option Brand
  | .primitive (.text _) => some .text
  | .primitive (.number _) => some .number
  | .primitive (.big _) => some .bigint
  | .primitive (.flag _) => some .boolean
  | .symbol _ => some .symbol
  | _ => none

def Brand.proto : Brand → Nat
  | .text => 22
  | .number => 23
  | .bigint => 24
  | .boolean => 25
  | .symbol => 26

def Brand.fn (b : Brand) := b.proto+5
def prototype (v : V) := (brand v).map Brand.proto
def valueKeyOf := key "valueOf"

def Brand.node (b : Brand) :=
  plain.put valueKeyOf (.data (.object b.fn) true false true)

def extension : List Object :=
  [Brand.text.node,Brand.number.node,Brand.bigint.node,Brand.boolean.node,Brand.symbol.node,
   plain,plain,plain,plain,plain]

def extend (h : Memory) :=
  {h with nodes:=h.nodes ++ extension}

def remember (s : State) (i : Nat) (v : V) := {s with wrapped:=some (i,v)}
def box := Assign.freshBox prototype remember
def bind (strict : Bool) := bindThis box global strict

def unbox (h : Memory) (receiver : V) : Option V := do
  let .object i := receiver | none
  let .object fn ← Indexed.read h i valueKeyOf | none
  let (j,v) ← h.extra.wrapped
  guard (decide (j = i))
  let b ← brand v
  guard (decide (fn = b.fn))
  return v

theorem preserved (strict : Bool) (h : Memory) (i : Nat) :
    bind strict h (.object i) = some (.object i,h) :=
  ArrayCallback.object_this

theorem strict (h : Memory) (x : V) : bind true h x = some (x,h) :=
  ArrayCallback.strict_this

theorem omitted (h : Memory) :
    bind false h .undef = some (.object global,h) ∧
    bind false h (.primitive .null) = some (.object global,h) := ⟨rfl,rfl⟩

theorem fresh {h t x y} (eligible : ArrayCallback.boxable x = true)
    (done : bind false h x = some (y,t)) :
    ∃ i o, y = .object i ∧ Assign.wrapper prototype x = some o ∧ h.node i = none ∧
      t.node i = some o ∧ t.extra.wrapped = some (i,x) := by
  obtain ⟨i,o,eq,made,first,node,slot⟩ :=
    ArrayCallback.wrapper_fresh (proto:=prototype) (record:=remember) eligible
      (ArrayCallback.bindThis_iff.mp done)
  rw [slot]
  exact ⟨i,o,eq,made,first,node,rfl⟩

theorem revealed {h v x} (ok : unbox h v = some x) :
    ∃ i b, v = .object i ∧ h.extra.wrapped = some (i,x) ∧ brand x = some b ∧
      ∀ call, Get call h i valueKeyOf v h.nodes.length (.normal (.object b.fn),h) := by
  cases v with
  | object i =>
    obtain ⟨f,read,ok⟩ := unpack ok
    cases f with
    | object fn =>
      obtain ⟨⟨j,y⟩,slot,ok⟩ := unpack ok
      obtain ⟨_,same,ok⟩ := unpack ok
      obtain ⟨b,found,ok⟩ := unpack ok
      obtain ⟨_,tested,ok⟩ := unpack ok
      cases ok
      have iEq := of_decide_eq_true (guarded same)
      have fnEq := of_decide_eq_true (guarded tested)
      subst j;subst fn
      exact ⟨_,_,rfl,slot,found,Indexed.get_data read⟩
    | _ => cases ok
  | _ => cases ok

theorem unboxed_original {h t x y v} (eligible : ArrayCallback.boxable x = true)
    (bound : bind false h x = some (y,t)) (got : unbox t y = some v) : v = x := by
  obtain ⟨_,_,_,_,_,_,slot⟩ := fresh eligible bound
  obtain ⟨_,_,_,also,_⟩ := revealed got
  exact congrArg Prod.snd (Option.some.inj (also.symm.trans slot))
end JsProof.Test262.AsyncIteratorThis
