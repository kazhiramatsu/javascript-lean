import Test262AsyncGeneratorGetterLookup
import Test262PromiseMethodPost

/-!
An await subscription uses the existing generator method capability as its continuation label. It allocates no extra promise. The marker is a private dispatch tag. The real terminal handlers, the native assimilation job and its forwarding reaction run in the shared PromiseMethod interpreter. All promise mutations go through execute.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open PromiseMethod (World Pair Job Link Segment)
open Async (Outcome)
open Values

inductive Op where
  | alloc
  | call (cap : Pair) (r : Outcome)
  | on (source : Nat) (cap : Pair) (link : Link)
  | check (ok : Bool)
  | native (job : Job)
  deriving Repr

abbrev Ops := List Op

def Op.act (s : World) : Op → Option World
  | .alloc => some s.allocate
  | .call cap r => s.attempt cap r
  | .on source cap link => s.listen source cap.dest (.reaction cap link)
  | .check ok => some (s.check ok)
  | .native job => PromiseMethod.handle s job

def execute (s : World) : Ops → Option World
  | [] => some s
  | op :: rest => do execute (← op.act s) rest

theorem Op.segment {s t : World} {op : Op} (run : op.act s = some t) : Segment s t := by
  cases op with
  | alloc => cases run; exact .allocate _
  | call => exact .attempt run
  | on => exact .listen run
  | check => cases run; exact .check _ _
  | native => exact .job run

theorem executed {s t : World} {ops : Ops} (run : execute s ops = some t) : Segment s t := by
  induction ops generalizing s with
  | nil => cases run; exact .refl _
  | cons op rest ih =>
    rw [execute] at run
    obtain ⟨_,step,tail⟩ := Async.bind_some run
    exact (Op.segment step).trans (ih tail)

def pair (id : Nat) : Pair := ⟨id,id⟩
def marker := Link.thenPair .absent .absent
def terminal := Link.thenPair .done .done
def on (promise dest : Nat) := Op.on promise (pair dest) marker
def deliver (promise dest : Nat) := Op.on promise (pair dest) terminal
def fulfil (id : Nat) (v : Async.Value) := Op.call (pair id) (.fulfilled v)
def rejectWith (id : Nat) (e : Async.Value) := Op.call (pair id) (.rejected e)
def object (id : Nat) := Async.Value.object (2*id+2)

structure Output where
  id : Nat
  value : Datum
  done : Bool
  deriving Repr

structure Test where
  actual : Datum
  expected : Datum
  deriving Repr

structure Client where
  heap : Store
  marked : Bool := false
  caught : Option Nat := none
  result : Option Output := none
  observed : List Test := []
  deriving Repr

structure State where
  world : World
  client : Client
  deriving Repr

abbrev Plan := Client × Ops

end JsProof.Test262.AsyncGeneratorGetter
