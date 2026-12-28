import ObjectTypedSearch

/-!
Typed search uses a captured slot length and an effectful conversion.
A bad receiver and an empty receiver both prevent conversion. Only
normal conversion opens a window. The concrete dispatch reads the
post-conversion state without changing the original window.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Search
open Values

open ArraySearch (Method Offset Window Query answer window)

structure Input (S : Type) where
  method : Method
  needle : Value
  length : S → Option Nat
  convert : S → Completion (Option Offset) × S
  read : S → Read

structure Backing (S A : Type) where
  ops : S → ArraySearch.Ops A
  heap : S → Heap A
  receiver : ObjectId

variable {S A : Type}

def Backing.query (d : Backing S A) (p : Input S) (s : S) (w : Window) : Query A :=
  ⟨d.ops s,p.method,d.receiver,p.needle,w⟩

def run (p : Input S) (s : S) : Completion Value × S :=
  match p.length s with
  | none => (.typeError,s)
  | some 0 => (.normal (answer p.method none),s)
  | some (n+1) =>
    match p.convert s with
    | (.typeError,t) => (.typeError,t)
    | (.throwValue e,t) => (.throwValue e,t)
    | (.normal off,t) =>
      let w := window p.method (n+1) off
      (.normal (answer p.method (result p.method p.needle (p.read t) w)),t)

inductive Invoked (d : Backing S A) (p : Input S) (s : S) : Completion Value × S → Prop where
  | invalid : p.length s = none → Invoked d p s (.typeError,s)
  | empty : p.length s = some 0 → Invoked d p s (.normal (answer p.method none),s)
  | invalidIndex : p.length s = some (n+1) → p.convert s = (.typeError,t) →
      Invoked d p s (.typeError,t)
  | thrown : p.length s = some (n+1) → p.convert s = (.throwValue e,t) →
      Invoked d p s (.throwValue e,t)
  | searched : p.length s = some (n+1) → p.convert s = (.normal off,t) →
      Matched (d.query p t (window p.method (n+1) off)) (d.heap t) (p.read t) i →
      Invoked d p s (.normal (answer p.method i),t)

variable {d : Backing S A} {p : Input S} {s : S} {out other : Completion Value × S}

def Faithful (d : Backing S A) (p : Input S) (s : S) :=
  ∀ n off t, p.length s = some (n+1) → p.convert s = (.normal off,t) →
    SnapshotOf (d.query p t (window p.method (n+1) off)) (d.heap t) (p.read t)

theorem replay (ok : Faithful d p s) : Invoked d p s (run p s) := by
  rw [run]
  cases size : p.length s with
  | none => exact .invalid size
  | some n =>
    cases n with
    | zero => exact .empty size
    | succ n =>
      dsimp only
      cases reply : p.convert s with
      | mk r t =>
        cases r with
        | typeError => exact .invalidIndex size reply
        | throwValue => exact .thrown size reply
        | normal off => exact .searched size reply (matched (ok n off t size reply))

theorem Invoked.runs (steps : Invoked d p s out) : run p s = out := by
  cases steps with
  | invalid len | empty len => rw [run,len]
  | invalidIndex len seen | thrown len seen => rw [run,len];dsimp only;rw [seen]
  | searched len seen yes =>
    have eq := yes.unique (matched yes.stable)
    rw [run,len]
    dsimp only
    rw [seen,eq]
    rfl

theorem Invoked.unique {otherBacking : Backing S A} (a : Invoked d p s out)
    (b : Invoked otherBacking p s other) : out = other := a.runs.symm.trans b.runs

theorem run_iff (ok : Faithful d p s) : run p s = out ↔ Invoked d p s out :=
  ⟨(fun eq => eq ▸ replay ok),Invoked.runs⟩

theorem empty_ignores (zero : p.length s = some 0)
    (alternate : S → Completion (Option Offset) × S) :
    run {p with convert := alternate} s = (.normal (answer p.method none),s) := by
  rw [run]
  dsimp only
  rw [zero]

end JsProof.Objects.TypedArrays.Search
