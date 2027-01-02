import FlowGlobalIdentityCell

/-!
Build the global table from this program's keys. A property
reference evaluates globalThis as a base before Get. The two
lookups are compared at runtime, with the special self comparison
evaluated in its original left-to-right order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalIdentityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Values (Text)
open Constants (Identity Addresses)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (Hook define define_eq)
open GlobalIdentity (V Own Wrote Restored setup Intrinsic Form Same Visible standardIds variableKey)
open GlobalPrimitive (num)
open FunctionNewComposition (read read_iff put put_iff)
variable {S : Type} {w u : Heap S} {k q : Key} {v old : V} {i : ObjectId} {rhs : V}
  {strict onlyStrict : Bool} {call : Hook} {h t : Store} {p : Script}
  {out : Objects.Completion V} {keys : List Text} {slot : Identity → ObjectId}

open GlobalIdentity (global initial start)
open GlobalVisibilityComposition (table table_eq)
open GlobalVisibility (Known identify)

def prepare (ids : Addresses) (keys : List Text) : Code Store Unit :=
  (isolate ({} : Object) (table ids (global::keys))).bind fun state =>
    .write (ObjectAt state.2) (define (.string variableKey) (.data .undef true true false))

theorem prepared (ids keys h) : store (prepare ids keys) h = some (start ids keys) := by
  rw [prepare,store_bind,isolate_eq,store_effect,table_eq]; rfl

def member (call : Hook) (k : Text) : Code Store V :=
  (read call 0 (.string global) 1).bind fun
  | .object i => read call i (.string k) 1
  | _ => .blocked "globalThis is not an object"

def compare (call : Hook) (k : Text) : Code Store Unit :=
  (read call 0 (.string k) 1).bind fun first =>
    (member call k).bind fun second => require (first = second) (.done ())

def self (call : Hook) (strict : Bool) : Code Store Unit :=
  (read call 0 (.string global) 1).bind fun first =>
    require ((Objects.TopLevel.Goal.script strict).thisValue 0 = first) <|
    (member call global).bind fun second =>
      (read call 0 (.string global) 1).bind fun third => require (second = third) (.done ())

theorem member_eq {name : Text} (ok : Same h name v) (call : Hook) :
    effect (member call name) h = some (v,h) := by
  obtain ⟨_,_,found,get⟩ := ok
  rw [member,sequence,trace_iff.mp (read_iff.mpr (found call))]
  exact trace_iff.mp (read_iff.mpr (get call))

theorem compare_ok {name : Text} (ok : Same h name v) (call : Hook) :
    store (compare call name) h = some h := by
  rw [compare,store_continue (trace_iff.mp (read_iff.mpr (ok.1 call))),
    store_continue (member_eq ok call),require,ite_eq_left rfl];rfl

theorem self_ok (ok : Same h global (.object 0)) (call strict) :
    store (self call strict) h = some h := by
  have hit := trace_iff.mp (read_iff.mpr (ok.1 call))
  rw [self,store_continue hit,GlobalPrimitiveComposition.guard_ok,
    store_continue (member_eq ok call),store_continue hit,require,ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

def probes (call : Hook) : List Text → Code Store Unit
  | [] => .done ()
  | k::ks => fetch (identify k) fun _ =>
    (compare call k).bind fun _ => probes call ks

theorem probes_known (ran : Trace (probes call keys) h () t) : Known keys := by
  induction keys generalizing h with
  | nil => exact fun _ m => nomatch m
  | cons k ks ih =>
    rw [probes] at ran
    cases seen : identify k with
    | none => rw [seen] at ran;cases Flow.VM.execution_iff.mp ran
    | some site =>
      rw [seen] at ran
      obtain ⟨_,_,rest⟩ := then_iff.mp ran
      intro j mem
      cases mem with
      | head => exact ⟨_,seen⟩
      | tail _ after => exact ih rest _ after

theorem probes_ok {ids : Addresses} (call : Hook)
    (visible : ∀ k ∈ keys, ∃ s, identify k = some s ∧ Same h k (s.slot.value ids)) :
    store (probes call keys) h = some h := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨_,found,same⟩ := visible k (.head _)
    rw [probes,found,fetch,store_prefix (compare_ok same call)]
    exact ih (fun j m => visible j (.tail _ m))

end JsProof.Test262.GlobalIdentityComposition
