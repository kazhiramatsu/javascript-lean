import JModelIteratorConcatBatch
import Test262IteratorConcatArrays
import FlowClassSpreadCollect

/-!
Spread retains the current iterator record while collecting items. When the helper is its source, the next hook accepts only the helper receiver with zero arguments and a consumed pending list.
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

def forward (a : Actions) (s : Session) (self : V) (args : List V) :
    Code Memory (Objects.Completion V) :=
  .read fun h => insist (decide (self = .object s.id) && args.isEmpty) <|
    (ask a (pending s h) .next).bind fun (next,exit) =>
      insist next.pending.isEmpty (.done exit)

theorem forward_eq (a : Actions) (s : Session) (self : V) (args : List V) (h : Memory) :
    effect (forward a s self args) h = IteratorConcatArrays.forward a s h self args := by
  rw [forward,effect,Flow.Linear.test,IteratorConcatArrays.forward]
  apply continue_eq
  rintro ⟨⟩
  rw [effect_ask]
  apply continue_eq
  rintro ⟨next,exit,t⟩
  dsimp only
  rw [Flow.Linear.test]
  rfl

theorem forwarded {a : Actions} {s : Session} {self : V} {args : List V} {h : Memory}
    (valid : (data ((hooks a s).call IteratorTrace.nextFn self args h).2).invalid = false) :
    let out := (hooks a s).call IteratorTrace.nextFn self args h
    self = .object s.id ∧ args = [] ∧ Ends (forward a s self args) h out.1 out.2 ∧
      ∃ t, IteratorConcat.Asked a (pending s h) h .next t out ∧ t.pending = [] := by
  have ok := IteratorConcatArrays.forwarded_call valid
  obtain ⟨owner,empty,rest⟩ := IteratorConcatArrays.forwarded ok
  exact ⟨owner,empty,Flow.Linear.trace_iff.mpr ((forward_eq _ _ _ _ _).trans ok),rest⟩

def spread (calls : Hooks Cell) (i : ObjectId) : Code Memory (List V) :=
  (Flow.Iteration.spread (ops calls i) 32).bind fun
    | (.exhausted,xs) => .read fun t => insist (!(data t).invalid) (.done xs)
    | _ => .blocked "spread stopped before exhaustion"

theorem spread_eq (calls : Hooks Cell) (i : ObjectId) (h : Memory) :
    effect (spread calls i) h = IteratorConcatArrays.spread calls h i := by
  rw [spread,sequence,Flow.Iteration.spread_effect,IteratorConcatArrays.spread]
  cases Spread.expand (ops calls i) h 32 with
  | none => rfl
  | some z =>
    obtain ⟨exit,t,xs⟩ := z
    cases exit with
    | exhausted => cases valid : (data t).invalid <;>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind,Flow.Iteration.pack,effect] <;>
        rw [valid] <;> rfl
    | _ => rfl

theorem exhausted {calls : Hooks Cell} {i : ObjectId} {h t : Memory} {xs : List V}
    (ran : Ends (spread calls i) h xs t) :
    Spread.Expands (ops calls i) h ⟨.exhausted,t,xs⟩ ∧ (data t).invalid = false :=
  IteratorConcatArrays.expanded ((spread_eq _ _ _).symm.trans (Flow.Linear.trace_iff.mp ran))

end JsProof.JSCert.Registered.ConcatArrays
