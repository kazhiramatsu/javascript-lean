import JModelIteratorConcatSpread

/-!
Allocate each literal array in source order and keep its address as an argument to the outer array. The next allocation always receives the committed literal heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatArrays
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatArrays (initial hooks pending ops)
open IteratorInner.ValuesPath (actions)
open IteratorTrace (Cell arrayProto)
open GeneratorMeta (key)
open Assignment.Closing (Hooks)
open ConcatClient (begin begin_eq ask effect_ask store_ask)

def array (xs : List V) : Code Memory ObjectId :=
  fetch (Arrays.literal (some arrayProto) (xs.map some)) fun obj =>
    emit fun h => h.allocate obj

theorem array_eq (xs : List V) (h : Memory) :
    effect (array xs) h = IteratorConcatArrays.array h xs := by
  rw [array,Flow.Linear.lookup,IteratorConcatArrays.array]
  apply continue_eq
  intro obj
  exact emit_effect _ _

def literal (xs : List Values.Datum) := array (xs.map Objects.Value.primitive)

def many : List (List Values.Datum) → Code Memory (List V)
  | [] => .done []
  | xs::xss => (literal xs).bind fun i =>
    (many xss).bind fun rest => .done (.object i::rest)

theorem many_eq (xss : List (List Values.Datum)) (h : Memory) :
    effect (many xss) h = IteratorConcatArrays.many h xss := by
  induction xss generalizing h with
  | nil => rfl
  | cons xs xss ih =>
    rw [many,sequence,literal,array_eq,IteratorConcatArrays.many,IteratorConcatArrays.literal]
    apply continue_eq
    rintro ⟨i,t⟩
    rw [sequence,ih]
    rfl

def source (xss : List (List Values.Datum)) : Code Memory ObjectId := (many xss).bind array

theorem source_eq (xss : List (List Values.Datum)) :
    effect (source xss) initial = IteratorConcatArrays.source xss := by
  rw [source,sequence,many_eq,IteratorConcatArrays.source]
  apply continue_eq
  rintro ⟨xs,t⟩
  exact array_eq xs t

end JsProof.JSCert.Registered.ConcatArrays
