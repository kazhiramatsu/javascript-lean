import JModelIteratorObservedPair
import Test262IteratorLazy

/-!
Retain helper receiver identity, the actual result heap and the checked constructor identity of custom exceptions. Any argument list passed to a helper resume has the same effect.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorObserved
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
open IteratorFrom (ObjectResult)
open Keyed.Constructor (doneKey valueKey)
open IteratorApply (Read read_iff)
open IteratorClosure (on)
variable {v : V} {name : Key} {expected : ObjectResult} {call : Calls Cell}
  {out : Response} {fixed : Bool}
open IteratorApply (Begin Asked beginHelper ask)
open IteratorProxyValue (customId)
variable {custom : Bool} {j : ObjectId} {q : Request}

def Created (fixed : Bool) (cx : Context Cell) (m : Method) (h : Memory) (i : ObjectId)
    (arg : V) (j : ObjectId) (t : Memory) :=
  if fixed then Ends (beginHelper cx m i arg) h j t else Begin cx m h i arg j t

theorem began :
    Created false cx m h i arg j t ↔ IteratorConsumer.Began cx m h i arg j t :=
  IteratorApply.begin_iff

theorem begin_iff :
    Created true cx m h i arg j t ↔ IteratorConsumer.beginHelper cx m h i arg = some (j,t) := by
  change Ends (beginHelper cx m i arg) h j t ↔ _
  rw [relation,Flow.Linear.runs_iff,IteratorApply.begin_eq]

theorem created (ok : Created true cx m h i arg j t) : Created false cx m h i arg j t :=
  IteratorApply.began ok

def Received (fixed : Bool) (ops : Hooks Cell) (h : Memory) (i : ObjectId)
    (q : Request) (out : Response) :=
  if fixed then Ends (ask ops i q) h out.1 out.2 else Asked ops h i q out

theorem received : Received false ops h i q out ↔ IteratorConsumer.Resumed ops h i q out :=
  IteratorApply.asked_iff

theorem ask_iff (args : List V) :
    Received true ops h i q out ↔ IteratorConsumer.resume ops h i q args = some out := by
  change Ends (ask ops i q) h out.1 out.2 ↔ _
  rw [relation,Flow.Linear.runs_iff,IteratorApply.ask_eq _ _ _ _ args]

theorem asked (ok : Received true ops h i q out) : Received false ops h i q out :=
  IteratorApply.asked ok

def Failed (fixed : Bool) (call : Calls Cell) (custom : Bool) : Response → Prop
  | (.typeError,_) => custom = false
  | (.throwValue (.object i),h) =>
    custom = true ∧ Field fixed call h i (key "constructor") (.object customId)
  | _ => False

theorem failed : Failed false call custom out ↔ IteratorLazy.ErrorIs call custom out := by
  obtain ⟨exit,h⟩ := out
  cases exit with
  | throwValue v =>
    cases v with
    | object => exact and_congr Iff.rfl property_iff
    | _ => rfl
  | _ => rfl

theorem error_iff : Failed true call custom out ↔ IteratorLazy.checkError custom out = true := by
  obtain ⟨exit,h⟩ := out
  cases exit with
  | typeError => rw [Failed,IteratorLazy.checkError,Bool.not_eq_true']
  | throwValue v =>
    cases v with
    | object => rw [Failed,IteratorLazy.checkError,Bool.and_eq_true_iff,decide_eq_true_iff,data_iff]
    | _ => constructor <;> intro bad <;> cases bad
  | _ => constructor <;> intro bad <;> cases bad

theorem failure (ok : Failed true call custom out) : Failed false call custom out :=
  failed.mpr (IteratorLazy.error_is (error_iff.mp ok) call)

end JsProof.JSCert.Registered.IteratorObserved
