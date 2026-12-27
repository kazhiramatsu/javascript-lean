import Test262AsyncGeneratorRequestsBuffer

/-!
Site labels identify source occurrences independently of execution order. The client inspects each of its three promise references once. Promise.all adds three element reactions. Nested catch handlers add two terminal reactions. The await client has one terminal reaction provided by asyncTest.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
inductive Site where
  | produce (slot : Nat)
  | inspect (slot : Nat)
  | collect (slot : Nat)
  | finish (slot : Nat)
  deriving Repr, DecidableEq

inductive Terminal where
  | catchOnly
  | report
  | success
  deriving Repr

inductive Role where
  | simple
  | reentrant
  | early (last : Fields)
  deriving Repr

structure Expect where
  slot : Nat
  request : Nat
  watch : Fields
  role : Role
  deriving Repr

structure SelectionJob where
  slot : Nat
  request : Nat
  value : Values.Datum
  counter : Option Values.Datum
  deriving Repr

inductive Tag where
  | resume (slot request : Nat)
  | callback (child : Nat) (watch : Expect)
  | awaitValue (cap : Nat) (selection : SelectionJob) (others : List SelectionJob)
  | collect (slot child cap : Nat)
  | finish (slot child : Nat) (method : Terminal)
  deriving Repr

abbrev Job := Async.Job Tag
abbrev Ops := List (AsyncEdge.Op Tag)

def site : Job → Site
  | (.resume slot _,_) => .produce slot
  | (.callback _ w,_) => .inspect w.slot
  | (.awaitValue _ w _,_) => .inspect w.slot
  | (.collect slot _ _,_) => .collect slot
  | (.finish slot _ _,_) => .finish slot

def Program.sites (p : Program) : List Site :=
  let shared : List Site := [.produce 0,.produce 1,.inspect 0,.inspect 1,.inspect 2,.finish 0]
  match p with
  | .joined .. => shared ++ [.collect 0,.collect 1,.collect 2]
  | .nested .. => shared ++ [.finish 1,.finish 2]
  | .waiting .. => shared

end JsProof.Test262.AsyncGeneratorRequests
