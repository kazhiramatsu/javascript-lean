import Test262ChainOperandLex

/-!
Use the current ordinary dense array values iterator with a complete done/value trace. Every delivered value is appended to the state in iteration order. The final done result is mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainOperand
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops run Runs run_iff)
open Objects.Iteration

namespace Spread
open Indexed (Layout World Step select Selected plain)

abbrev Log := List V

def append (v : V) (h : Heap Log) : Option (Heap Log) :=
  some {h with extra := h.extra ++ [v]}

variable {p : Layout} {w u : World Log} {n a : Nat} {k : Indexed.Kind}

def inert : Objects.Calls Log := fun _ _ _ h => (.typeError,h)

theorem selection {item} (ok : Selected (plain p) a n w k item) :
    item.2.heap.extra = w.heap.extra := by
  cases ok with
  | key => rfl
  | value got =>
    obtain ⟨v,t⟩ := item
    have eq := (Indexed.plain_element got inert).1
    cases eq
    rfl
  | entry got =>
    have eq := (Indexed.plain_element got inert).1
    cases eq
    rfl

theorem step {out} (ok : Step (plain p) w out) : out.2.heap.extra = w.heap.extra := by
  cases ok with
  | completed _ => rfl
  | exhausted _ found _ _ =>
    cases (Indexed.plain_length found).1
    rfl
  | emit _ found _ _ picked =>
    cases (Indexed.plain_length found).1
    exact selection picked

theorem ordered {xs} (ok : ArrayBody.Walk p append xs w u) :
    u.heap.extra = w.heap.extra ++ xs := by
  induction ok with
  | done called _ =>
    rw [List.append_nil]
    exact step called
  | next called _ ran _ ih =>
    cases ran
    rw [ih]
    change (_ ++ [_]) ++ _ = _
    rw [step called,List.append_assoc]
    rfl

def layout : Layout := ⟨0,4⟩

def arguments (h : Heap Log) (xs : List V) : Option (Outcome Log (List V)) := do
  let array ← Objects.Arrays.literal (some layout.array) (xs.map some)
  let (i,t) := h.allocate array
  let w ← ArrayBody.drain layout append xs (Indexed.start t i .value)
  pure (.normal xs,w.heap)

def Delivered (h : Heap Log) (xs : List V) (u : Heap Log) : Prop :=
  ∃ array w, Objects.Arrays.literal (some layout.array) (xs.map some) = some array ∧
    ArrayBody.Walk layout append xs (Indexed.start (h.allocate array).2 h.nodes.length .value) w ∧
    w.cursor.source = none ∧ u = w.heap ∧ u.extra = h.extra ++ xs

theorem arguments_iff {h xs t} :
    arguments h xs = some (.normal xs,t) ↔ Delivered h xs t := by
  constructor
  · intro ok
    obtain ⟨o,built,ok⟩ := unpack ok
    obtain ⟨w,walked,done⟩ := unpack ok
    cases done
    have history := ArrayBody.drained walked
    exact ⟨o,w,built,history,history.exhausted,rfl,ordered history⟩
  · rintro ⟨o,w,built,walk,_,rfl,_⟩
    exact repack built (repack walk.run rfl)

end Spread

end JsProof.Test262.ChainOperand
