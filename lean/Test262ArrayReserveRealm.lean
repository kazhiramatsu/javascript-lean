import Test262ArrayReserveSyntax
import ObjectArrayReserve
import ObjectProxyDispatch
import ObjectRules

/-!
The receiver, proxy target, inherited Array constructor, intrinsic species
getter and array-like getter are distinct identities. The proxy trap only
special-cases length. Forwarding uses the target as its own receiver. All
proxy reads are checked against the target's post-trap own descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayReserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey)
open ArraySearch (truncate toLength limit)
open ArraySpecies (ctorKey speciesKey)
open Reservation (Fault)
set_option exponentiation.threshold 4096

inductive Event where
  | length | getter | trap | constructor | species | poisoned | callback | setter
  | fresh (n : Nat) | construct (n : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Locals where
  form : Receiver
  captured : Number
  counts : Counts
  log : List Event := []
  deriving Repr, Lean.ToExpr

abbrev Memory := Heap Locals

def mark (h : Memory) (e : Event) : Memory :=
  { h with extra := {h.extra with log := e :: h.extra.log} }

def numeric (x : Number) : V := .primitive (.number x)

def src := 0
def target := 1
def proto := 2
def ctor := 3
def callback := 4
def getter := 5
def setter := 6
def identity := 7
def handler := 8
def trap := 9
def poison := 10
def rangeProto := 11
def sentinelProto := 12

def left : Object := {properties := [
  (key "0",.accessor (some poison) none true true),
  (key "4294967295",.accessor (some poison) none true true),
  (key "4294967296",.accessor (some poison) none true true)]}

def receiver (n : Number) : Receiver → Object
  | .guarded => left.put lengthKey (.fresh (numeric n))
  | .accessor => {properties := [(lengthKey,.accessor (some getter) (some setter) false false)]}
  | .data => {properties := [(lengthKey,.fresh (numeric n))]}
  | .proxy => {}

def realm (form : Receiver) (before : Counts) (n : Number) : Memory :=
  { nodes := [
      receiver n form, Arrays.build (some proto) 0 [],
      {properties := [(ctorKey,.data (.object ctor) true false true)]},
      {properties := [(speciesKey,.accessor (some identity) none false true)]},
      {},{},{},{},
      {properties := [(key "get",.fresh (.object trap)),(key "set",.fresh (.object setter))]},
      {},{},{},{}],
    extra := ⟨form,n,before,[]⟩ }

def exception (p : Nat) (h : Memory) : V × Memory :=
  let (i,t) := h.allocate {prototype := some p}
  (.object i,t)

theorem distinct (p : Nat) (h : Memory) :
    ∃ i, (exception p h).1 = .object i ∧ h.node i = none ∧
      (exception p h).2.node i = some {prototype := some p} ∧
      ∀ j o, h.node j = some o → (exception p h).2.node j = some o :=
  ⟨_,rfl,h.allocate_fresh {prototype:=some p},Heap.node_allocate ..,
    fun _ _ hit => Heap.allocate_preserves hit _⟩

def raiseError {α : Type} (p : Nat) (h : Memory) : Outcome Locals α :=
  let (e,t) := exception p h
  (.throwValue e,t)

def increase (h : Memory) (writing : Bool) : Memory :=
  let c := h.extra.counts
  let counts := if writing then {c with write := c.write + 1} else {c with cb := c.cb + 1}
  mark {h with extra := {h.extra with counts}} (if writing then .setter else .callback)

def invoke : Calls Locals := fun f r _ h =>
  if f = getter ∧ r = .object src then (.normal (numeric h.extra.captured),mark h .getter)
  else if f = identity then (.normal r,mark h .species)
  else if f = poison then raiseError sentinelProto (mark h .poisoned)
  else if f = setter then (.normal .undef,increase h true)
  else if f = callback then (.normal .undef,increase h false)
  else (.typeError,h)

def links : Proxies.Hooks Locals :=
  { Proxies.inert with
    link := fun h i =>
      if i = src ∧ h.extra.form = .proxy then .live target handler else .ordinary
    lookup := fun h i method =>
      let name := if method = .read then "get" else "set"
      match Objects.get invoke h i (key name) (.object i) h.nodes.length with
      | some (.normal (.object f),t) => (.normal (some f),t)
      | _ => (.typeError,h)
    read := fun h f self obj k r =>
      if f = trap ∧ self = handler ∧ obj = target ∧ r = .object src then
        if k = lengthKey then (.normal (numeric h.extra.captured),mark h .trap)
        else (Objects.get invoke h obj k (.object obj) h.nodes.length).getD (.typeError,h)
      else (.typeError,h)
    write := fun h f self obj _ _ _ =>
      if f = setter ∧ self = handler ∧ obj = target then (.normal true,increase h true)
      else (.typeError,h) }

def read (h : Memory) (i : Nat) (k : Key) :=
  let before := if k = lengthKey then mark h .length
    else if k = ctorKey then mark h .constructor else h
  Proxies.get links invoke before i k (.object i)

def assign (h : Memory) (n : Number) : Option Memory := do
  guard (decide (h.extra.form = .guarded))
  let (.normal true,t) ← Objects.set invoke h src lengthKey (numeric n) (.object src)
    h.nodes.length | none
  return t

theorem assigned {h t : Memory} {n : Number} (ok : assign h n = some t) :
    h.extra.form = .guarded ∧
    Set invoke h src lengthKey (numeric n) (.object src) h.nodes.length (.normal true,t) := by
  obtain ⟨_,yes,rest⟩ := unpack ok
  obtain ⟨⟨out,u⟩,done,e⟩ := unpack rest
  refine ⟨of_decide_eq_true (guarded yes),?_⟩
  cases out with
  | normal v => cases v <;> cases e; exact set_iff.mpr done
  | _ => cases e
end JsProof.Test262.ArrayReserve
