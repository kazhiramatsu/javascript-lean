import Test262DateStatic
import Test262DateGetterRead

/-!
Nested Date.UTC values pass through the one-argument constructor and
TimeClip. Each birth extends the heap while keeping all previous dates
and method identities, including previously updated slots.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateSetter
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table)
open DateStatic (Ready Called)
open DateRealm (Created Holds)
open TemporalLex (Tokens Reader take)
open DateExpr.Parser (signed)
open DateGetter.Parser (fields parts)

inductive Birth where
  | direct (x : Dates.Input)
  | utc (p : Parts)
  deriving Lean.ToExpr

def Birth.eval : Birth → Option Epoch
  | .direct x => x.eval
  | .utc p => Dates.Input.eval (.fields p)

def nested : Epoch → Dates.Input
  | .invalid => .invalid
  | .finite n => .millis n

theorem nested_eval {e : Epoch} (h : e.Valid) : (nested e).eval = some e := by
  cases e with
  | invalid => rfl
  | finite n =>
    have range : -limit ≤ n ∧ n ≤ limit := h
    have safe : exact n = true := decide_eq_true
      ⟨Int.le_trans (by decide : -9007199254740991 ≤ -limit) range.1,
        Int.le_trans range.2 (by decide : limit ≤ 9007199254740991)⟩
    rw [nested,Dates.Input.eval,safe,ite_eq_left rfl,Epoch.clip,ite_eq_left range]

inductive Build (r : Table) (fn : ObjectId) (w : World S) : Birth → Epoch → Prop where
  | direct : Construct x e → Build r fn w (.direct x) e
  | utc : Called r fn w p e → Construct (nested e) e → Build r fn w (.utc p) e

variable {S : Type} {w t : World S} {r : Table} {fn i : ObjectId} {e : Epoch}

theorem built (pre : Ready r fn w) {b} (ok : Birth.eval b = some e) :
    Build r fn w b e ∧ e.Valid := by
  cases b with
  | direct x =>
    obtain ⟨build,h⟩ := construct (x := x) ok
    exact ⟨.direct build,h⟩
  | utc p =>
    have v := (construct (x := .fields p) ok).2
    exact ⟨.utc (DateStatic.called pre ok) (construct (nested_eval v)).1,v⟩

structure New (r : Table) (fn : ObjectId) (w : World S) (b : Birth)
    (i : ObjectId) (e : Epoch) (t : World S) : Prop where
  evaluate : Build r fn w b e
  allocate : Created r.realm w e i t

theorem fresh (pre : Ready r fn w) {b} (ok : Birth.eval b = some e) :
    ∃ i t, New r fn w b i e t ∧ Ready r fn t := by
  obtain ⟨run,valid⟩ := built pre ok
  obtain ⟨i,t,init⟩ := DateRealm.create pre.table.base valid
  exact ⟨i,t,⟨run,init⟩,pre.preserved init.extendsOld⟩

theorem keep (obj : Holds r.realm w i e) (ext : w.extendsHeap t) : Holds r.realm t i e := by
  obtain ⟨node,slot⟩ := ext.2 _ _ obj.node
  exact ⟨node,slot.trans obj.slot,obj.valid⟩

namespace Parser

def utc (t : Tokens) : Option (Parts × Tokens) := do
  let (xs,t) ← fields 7 (← take [.word "Date",.dot,.word "UTC",.lp] t)
  return (← parts xs,t)

def birth (ts : Tokens) : Option (Birth × Tokens) := do
  let t ← take [.word "new",.word "Date",.lp] ts
  if let some t := take [.word "NaN",.rp] t then return (.direct .invalid,t)
  if let some (p,t) := utc t then return (.utc p,← take [.rp] t)
  let (xs,t) ← fields 7 t
  if let [n] := xs then return (.direct (.millis n),t)
  return (.direct (.fields (← parts xs)),t)

end Parser

end JsProof.Test262.DateSetter
