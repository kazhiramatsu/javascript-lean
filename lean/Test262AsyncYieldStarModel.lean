import Test262AsyncYieldStarTestsAt
import Test262AsyncYieldStarParse

/-!
The nested client submits at most one outstanding generator request. The request has a capability, its own given argument, and a delivery slot. The adapter result and generator result are distinct fresh records. A post is a direct enqueue of NewPromiseResolveThenableJob, without manufacturing an additional promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open Values (Text)

inductive Tag where
  | resumeReturn (req : Nat)
  | assimilate (cap id fn index : Nat)
  | wrap (cap req : Nat) (expected : Text)
  | inner (req : Nat) (adapter : Option Reply)
  | body (req : Nat)
  | observer (req child : Nat)
  | finish (child : Nat) (paired : Bool)
  deriving Repr, DecidableEq

abbrev Job := Async.Job Tag
abbrev Tasks := Async.State Tag

inductive Op where
  | alloc
  | settle (id : Nat) (result : Async.Outcome)
  | on (id : Nat) (tag : Tag)
  | post (cap id fn index : Nat)
  deriving Repr

def Op.fresh : List Op → Nat → Nat
  | [],n => n
  | .alloc :: more,n => fresh more (n+1)
  | _ :: more,n => fresh more n

structure Active where
  req : Nat
  round : Round
  later : List Round
  received : Option Reply := none

inductive Phase where
  | executing
  | suspended
  | completed
  deriving Repr, DecidableEq

structure Data where
  heap : Heap
  binding : Binding
  phase : Phase := .suspended
  active : Option Active := none
  requests : List Request := []
  replies : List Reply := []
  claims : Bool := true
  signals : List Async.Value := []
  logSizes : List Nat := []

def Data.running (d : Data) (req : Nat) : Option Active := do
  let a ← d.active
  guard (a.req = req ∧ d.phase = .executing ∧ a.received = none)
  return a

def Data.note (d : Data) := {d with logSizes := d.logSizes ++ [d.heap.extra.events.length]}

abbrev World := AsyncEdge.World Tag Data
abbrev Transition := Option (Data × List Op)

def awaited (cap : Nat) (v : Values.Datum) (tag : Tag) : List Op :=
  [.alloc,.settle cap (.fulfilled (.scalar v)),.on cap tag]

def wrapped (req : Nat) := Async.Value.object (100 + req * 2)
def result (req : Nat) := Async.Value.object (101 + req * 2)

def forwarded (first : Bool) (r : Request) : Values.Datum :=
  if first then .undef else r.input

theorem first_ignored (arg : Option Text) :
    forwarded true ⟨.next,arg⟩ = .undef := rfl

theorem forwarded_argument (op : Method) (arg : Option Text) :
    forwarded false ⟨op,arg⟩ = (Request.mk op arg).input := rfl

end JsProof.Test262.AsyncYieldStar
