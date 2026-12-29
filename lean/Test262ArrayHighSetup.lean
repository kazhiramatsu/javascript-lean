import Test262ArrayHighSyntax
import Test262ArrayReserveMachine
import Test262ArrayReserveSizes

/-!
Initializer expressions are scalar, so duplicate keys retain the last
value without eliding getter effects. Array assignments preceding proxy
construction are ordinary keys, outside the array-index interval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHigh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open ArrayReserve (Size)
set_option exponentiation.threshold 4096
open ArrayReserve (Memory Locals src target ctor proto handler trap numeric)
open Iteration

def Atom.eval : Atom → Option V
  | .literal d => some (.primitive d)
  | .power s => s.resolve.map numeric

inductive Denotes : Atom → V → Prop where
  | literal : Denotes (.literal d) (.primitive d)
  | power : s.Yields n → Denotes (.power s) (numeric n)

def values : List Atom → Option (List V)
  | [] => some []
  | a::xs => do
    let v ← a.eval
    return v::(← values xs)

inductive Many : List Atom → List V → Prop where
  | nil : Many [] []
  | cons : Denotes a v → Many xs vs → Many (a::xs) (v::vs)

theorem denotes {a : Atom} {v : V} (ok : a.eval = some v) : Denotes a v := by
  cases a with
  | literal => cases ok;exact .literal
  | power s =>
    obtain ⟨_,n,rfl⟩ := Assign.map_some ok
    exact .power (Size.yields n)

theorem many {xs : List Atom} {vs : List V} (ok : values xs = some vs) : Many xs vs := by
  induction xs generalizing vs with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,x,rest⟩ := unpack ok
    obtain ⟨_,items,e⟩ := unpack rest
    cases e
    exact .cons (denotes x) (ih items)

def plain (o : Object) : Entries → Option Object
  | [] => some o
  | (k,a)::xs => do plain (o.put k (.fresh (← a.eval))) xs

inductive Literal : Object → Entries → Object → Prop where
  | nil : Literal o [] o
  | property : Denotes a v → Literal (o.put k (.fresh v)) xs z → Literal o ((k,a)::xs) z

theorem literal {xs : Entries} {o t : Object} (ok : plain o xs = some t) : Literal o xs t := by
  induction xs generalizing o with
  | nil => cases ok;exact .nil
  | cons p _ ih =>
    obtain ⟨k,a⟩ := p
    obtain ⟨_,x,rest⟩ := unpack ok
    exact .property (denotes x) (ih rest)

def write (h : Memory) (i : Nat) (k : Key) (v : V) : Option Memory := do
  let (.normal true,t) ← Objects.set ArrayReserve.invoke h i k v (.object i) h.nodes.length | none
  return t

def Written (h : Memory) (i : Nat) (k : Key) (v : V) (t : Memory) :=
  Set ArrayReserve.invoke h i k v (.object i) h.nodes.length (.normal true,t)

theorem written {h t : Memory} {i : Nat} {k : Key} {v : V} (ok : write h i k v = some t) :
    Written h i k v t := by
  obtain ⟨⟨out,u⟩,done,e⟩ := unpack ok
  cases out with
  | normal v => cases v <;> cases e; exact set_iff.mpr done
  | _ => cases e

def install (h : Memory) : Entries → Option Memory
  | [] => some h
  | (k,a)::xs => do
    guard (decide (k ≠ lengthKey ∧ k.arrayIndex = none))
    let v ← a.eval
    let u ← write h target k v
    install u xs

inductive Installed : Memory → Entries → Memory → Prop where
  | nil : Installed h [] h
  | next : k ≠ lengthKey → k.arrayIndex = none → Denotes a v →
      Written h target k v u → Installed u xs z → Installed h ((k,a)::xs) z

theorem installed {h t : Memory} {xs : Entries} (ok : install h xs = some t) :
    Installed h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons p _ ih =>
    obtain ⟨k,a⟩ := p
    obtain ⟨_,ordinary,rest⟩ := unpack ok
    obtain ⟨notLength,noIndex⟩ := of_decide_eq_true (guarded ordinary)
    obtain ⟨_,x,rest⟩ := unpack rest
    obtain ⟨_,put,tail⟩ := unpack rest
    exact .next notLength noIndex (denotes x) (written put) (ih tail)

def source (o : Object) :=
  (ArrayReserve.realm .data {} .posZero).setNode src o

-- The length expression in this particular trap has no side effects.
-- Its resolved value records the exact-power answer on each length read.
def live (n : Number) :=
  (ArrayReserve.realm .proxy {} n).setNode handler
    {properties := [(key "get",.fresh (.object trap))]}

def setup : Initial → Option Memory
  | .object xs => (plain {} xs).map source
  | .proxy xs size => do install (live (← size.resolve)) xs

inductive Built : Initial → Memory → Prop where
  | ordinary : Literal {} xs o → Built (.object xs) (source o)
  | trapped : size.Yields n → Installed (live n) xs t → Built (.proxy xs size) t

theorem built {a : Initial} {h : Memory} (ok : setup a = some h) : Built a h := by
  cases a with
  | object xs =>
    obtain ⟨_,props,rfl⟩ := Assign.map_some ok
    exact .ordinary (literal props)
  | proxy xs size =>
    obtain ⟨_,n,rest⟩ := unpack ok
    exact .trapped (Size.yields n) (installed rest)
end JsProof.Test262.ArrayHigh
