import ObjectIteratorJoin

/-!
Acquisition and its exact abrupt paths. A throw from separator
conversion enters IteratorClose before any next lookup. A throw
from the subsequent getter retains exactly its own final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Join
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

inductive Opened (o : Ops S) (h : Heap S) (sep : Value) :
    Value → Outcome S Ready → Prop where
  | primitive (p) : Opened o h sep (.primitive p) (.typeError,h)
  | symbol (x) : Opened o h sep (.symbol x) (.typeError,h)
  | raise (cv : delimiter o h sep = some (.throwValue e,t))
      (unwind : Closed o.hooks t i (.throwValue e) out) :
      Opened o h sep (.object i) out
  | invalid (cv : delimiter o h sep = some (.typeError,t))
      (unwind : Closed o.hooks t i .typeError out) :
      Opened o h sep (.object i) out
  | capture (cv : delimiter o h sep = some (.normal s,t))
      (found : Captured o.hooks t i result) :
      Opened o h sep (.object i) (Outcome.map (fun r => ⟨r,s⟩) result)

variable {o : Ops S} {h t : Heap S} {self sep e : Value}
  {i : ObjectId} {s : Text} {out : Outcome S Ready}

theorem Opened.run (a : Opened o h sep self out) : prepare o h self sep = some out := by
  cases a with
  | primitive | symbol => rfl
  | raise cv unwind | invalid cv unwind => rw [prepare,cv]; exact close_iff.mpr unwind
  | @capture t s i result cv found =>
    rw [prepare,cv]
    change (do return Outcome.map (fun r => Ready.mk r s) (← direct o.hooks t i)) = _
    rw [direct_iff.mpr found];rfl

theorem prepare_iff : prepare o h self sep = some out ↔ Opened o h sep self out := by
  refine ⟨?_,Opened.run⟩
  cases self with
  | primitive p => intro ok; cases ok; exact .primitive p
  | symbol x => intro ok; cases ok; exact .symbol x
  | object i =>
    rw [prepare]
    cases cv : delimiter o h sep with
    | none => intro bad; cases bad
    | some result =>
      obtain ⟨c,u⟩ := result
      cases c with
      | typeError => exact fun ok => .invalid cv (close_iff.mp ok)
      | throwValue e => exact fun ok => .raise cv (close_iff.mp ok)
      | normal x =>
        intro ok
        change (do
          return Outcome.map (fun r => Ready.mk r x) (← direct o.hooks u i)) = some out at ok
        cases read : direct o.hooks u i with
        | none => rw [read] at ok;cases ok
        | some result =>
          rw [read] at ok;cases ok
          exact .capture cv (direct_iff.mp read)

theorem close_throw {A} {hooks : Hooks S} {w : Outcome S A}
    (a : Closed hooks h i (.throwValue e) w) :
    w.1 = .throwValue e ∧
      ∃ read, Get hooks.call h i Assignment.Closing.returnKey (.object i) h.nodes.length read ∧
        w.2 = (Assignment.Closing.invoke hooks i read).2 := by
  obtain ⟨read,get,rfl⟩ := a
  exact ⟨rfl,read,get,rfl⟩

theorem separator_throws (cv : delimiter o h sep = some (.throwValue e,t))
    (ok : prepare o h (.object i) sep = some out) :
    Closed o.hooks t i (.throwValue e) out ∧ out.1 = .throwValue e := by
  rw [prepare,cv] at ok
  have c : Closed o.hooks t i (.throwValue e) out := close_iff.mp ok
  exact ⟨c,(close_throw c).1⟩

theorem next_throws {u : Heap S} (cv : delimiter o h sep = some (.normal s,t))
    (bad : Captured o.hooks t i (.throwValue e,u)) :
    prepare o h (.object i) sep = some (.throwValue e,u) :=
  (Opened.capture cv bad).run

end JsProof.Objects.Iteration.Join
