import JModelIteratorApplyDemand
import JModelIteratorActionsRequest
import JModelIteratorPropertyAccess
import Test262IteratorConsumer

/-!
A helper call must first produce a suspended object. Its later next or return request resolves a different method. The source relation checks a read with the supplied getter hooks, while the executable checker requests a data slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorApply
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}

open IteratorInputs (intrinsicAt)
open IteratorConsumer (function)
open IteratorProperty (load loaded)

def Read (call : Calls Cell) (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  Ends (load call i k) h (.normal v) h

theorem read_iff {call : Calls Cell} {k : Key} {v : V} :
    Read call h i k v ↔ Get call h i k (.object i) h.nodes.length (.normal v,h) := loaded

def beginHelper (cx : Context Cell) (m : Method) (i : ObjectId) (arg : V) : Code Memory ObjectId :=
  insist m.suspends <| .read fun h => insist (intrinsicAt h i m) <|
    (dispatch cx 4 m (.object i) arg none).bind fun
      | .normal (.object j) => .read fun t => insist (!(data t).invalid) (.done j)
      | _ => .blocked "expected a suspended helper"

theorem begin_eq (cx : Context Cell) (m : Method) (i : ObjectId) (arg : V) (h : Memory) :
    effect (beginHelper cx m i arg) h = IteratorConsumer.beginHelper cx m h i arg := by
  rw [beginHelper,Flow.Linear.test,IteratorConsumer.beginHelper]
  apply continue_eq
  rintro ⟨⟩
  rw [effect,Flow.Linear.test]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,dispatch_eq]
  apply continue_eq
  rintro ⟨exit,u⟩
  cases exit with
  | normal v =>
    cases v with
    | object => dsimp only; rw [effect,Flow.Linear.test]; rfl
    | _ => rfl
  | _ => rfl

def Begin (cx : Context Cell) (m : Method) (h : Memory) (i : ObjectId) (arg : V)
    (j : ObjectId) (t : Memory) :=
  m.suspends = true ∧ Read cx.hooks.call h i (key m.label) (.object m.id) ∧
    Ends (dispatch cx 4 m (.object i) arg none) h (.normal (.object j)) t ∧
    (data t).invalid = false

theorem begin_iff {j : ObjectId} :
    Begin cx m h i arg j t ↔ IteratorConsumer.Began cx m h i arg j t :=
  and_congr Iff.rfl (and_congr read_iff (and_congr dispatch_iff Iff.rfl))

theorem began {j : ObjectId} (ok : Ends (beginHelper cx m i arg) h j t) :
    Begin cx m h i arg j t := by
  rw [relation,Flow.Linear.runs_iff,begin_eq] at ok
  exact begin_iff.mpr (IteratorConsumer.began ok)

def ask (ops : Hooks Cell) (i : ObjectId) (q : Request) : Code Memory (Objects.Completion V) :=
  .read fun h =>
    insist (decide (staticRead h i (IteratorFrom.property q) = some (.object (function q)))) <|
      (IteratorFrames.dispatch ops i q).bind fun exit =>
        .read fun u => insist (!(data u).invalid) (.done exit)

theorem ask_eq (ops : Hooks Cell) (i : ObjectId) (q : Request) (h : Memory) (args : List V) :
    effect (ask ops i q) h = IteratorConsumer.resume ops h i q args := by
  rw [ask,effect,Flow.Linear.test,IteratorConsumer.resume]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,IteratorFrames.dispatch_eq]
  apply continue_eq
  rintro ⟨exit,u⟩
  rw [effect,Flow.Linear.test]
  rfl

def Asked (ops : Hooks Cell) (h : Memory) (i : ObjectId) (q : Request) (out : Response) :=
  Read ops.call h i (IteratorFrom.property q) (.object (function q)) ∧
    Ends (IteratorFrames.dispatch ops i q) h out.1 out.2 ∧ (data out.2).invalid = false

theorem asked_iff {q : Request} {out : Response} :
    Asked ops h i q out ↔ IteratorConsumer.Resumed ops h i q out :=
  and_congr read_iff (and_congr IteratorFrames.dispatch_iff Iff.rfl)

theorem asked {q : Request} (ok : Ends (ask ops i q) h result t) :
    Asked ops h i q (result,t) := by
  rw [relation,Flow.Linear.runs_iff,ask_eq _ _ _ _ []] at ok
  exact asked_iff.mpr (IteratorConsumer.resumed ok)

end JsProof.JSCert.Registered.IteratorApply
