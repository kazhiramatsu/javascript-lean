import FlowClassInspectThen
import FlowClassCommandAfter
import FlowClassLinearScope
import FlowClassJournal
import FlowClassLinearGuard
import FlowLinearIsolate
import Test262ProxyCallFacts

/-! Read from the current frame, preferring local bindings. Receiver and
    target identities stay separate when inspecting argument arrays. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code StoreState
abbrev Body := Flow.Linear.Code Frame

variable {S : Type}

def term (f : Frame) : Term → Flow.Linear.Code S V
  | .value v => .done v
  | .binding x => fetch (f.resolve x) .done
  | .self => fetch f.self .done
  | .own x k => fetch (f.owner x) fun i =>
    fetch (f.store.data i) fun o =>
    fetch (o.own k) fun
    | .data v .. => .done v
    | _ => .blocked "accessor reads are outside this trap body"
  | .count x => fetch (f.owner x) fun i =>
    fetch (f.store.data i) fun o =>
    .done (num (Keys.collect .enumerable o o.ownKeys).length)

theorem term_read (s : S) (f x) : Reads s (term f x) (f.evaluate x) := by
  cases x with
  | value => rfl
  | binding | self => exact Reads.take _
  | own =>
    rw [term,Frame.evaluate]
    apply Reads.fetch
    intro i
    apply Reads.fetch
    intro o
    apply Reads.fetch
    intro d
    cases d <;> rfl
  | count =>
    rw [term,Frame.evaluate]
    apply Reads.fetch
    intro i
    apply Reads.fetch
    intro o
    rfl

def terms (f : Frame) : List Term → Flow.Linear.Code S (List V)
  | [] => .done []
  | x::xs => (term f x).bind fun v => (terms f xs).bind fun vs => .done (v :: vs)

theorem terms_read (s : S) (f xs) : Reads s (terms f xs) (f.operands xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [terms,Frame.operands]
    apply (term_read s f x).bind
    intro v
    apply ih.bind
    intro vs
    rfl

def verify (f : Frame) : Expect → Flow.Linear.Code S Event
  | .same x y => (term f x).bind fun a =>
    (term f y).bind fun b => fetch (compareValues a b) .done
  | .truth x => (term f x).bind fun a => insist (decide (a = flag true)) (.done .truth)

theorem verify_read (s : S) (f a) : Reads s (verify f a) (observe f a) := by
  cases a with
  | same x y =>
    rw [verify,observe]
    apply (term_read s f x).bind
    intro v
    apply (term_read s f y).bind
    intro z
    exact Reads.take _
  | truth x =>
    rw [verify,observe]
    apply (term_read s f x).bind
    intro v
    apply Reads.insist
    rfl

end JsProof.Test262.ProxyCall.TrapFlow
