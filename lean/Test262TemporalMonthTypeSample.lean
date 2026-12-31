import Test262TemporalMonthTypeData

/-!
Evaluate each array element exactly once and retain its identity through the for-of traversal. Only Symbol advances the symbol supply. Only the object with an own toString requires allocating an object and an arrow.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii str)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan prepared)
open TemporalISOResolution (Context site keys supported leading)
open Conversion (toStringKey)
open Values (Datum)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {x y : V}

inductive Supplied (r : Realm) (fn : ObjectId) (w : World S) : Sample → V → World S → Prop where
  | number {n : Nat} : Supplied r fn w (.number n) (numeral n) w
  | big {n : Nat} : Supplied r fn w (.big n) (.primitive (.big n)) w
  | flag {b} : Supplied r fn w (.flag b) (.primitive (.flag b)) w
  | null : Supplied r fn w .null (.primitive .null) w
  | symbol : Supplied r fn w .symbol (.symbol w.symbol) {w with symbol := w.symbol+1}
  | box {n : Nat} : Supplied r fn w (.box n) (.object w.heap.nodes.length) (makeBox r fn w)

inductive Backed (r : Realm) (fn : ObjectId) (w : World S) : Sample → V → Prop where
  | number {n : Nat} : n < 10 → Backed r fn w (.number n) (numeral n)
  | big {n : Nat} : n < 10 → Backed r fn w (.big n) (.primitive (.big n))
  | flag {b} : Backed r fn w (.flag b) (.primitive (.flag b))
  | null : Backed r fn w .null (.primitive .null)
  | symbol {k} : Backed r fn w .symbol (.symbol k)
  | box {n i j : Nat} : n < 10 → Boxed r fn i j w → Backed r fn w (.box n) (.object i)

variable {q : Sample} {qs : List Sample} {vs : List V}

theorem Backed.more (h : Backed r fn w q x) (ext : w.extendsHeap t) : Backed r fn t q x := by
  cases h with
  | number d => exact .number d
  | big d => exact .big d
  | flag => exact .flag
  | null => exact .null
  | symbol => exact .symbol
  | box d b => exact .box d (b.more ext)

theorem supply (r : Realm) (fn : ObjectId) (w : World S) (ok : q.ok = true) :
    ∃ x t, Supplied r fn w q x t ∧ Backed r fn t q x ∧ w.extendsHeap t := by
  cases q with
  | number n => exact ⟨_,_,.number,.number (of_decide_eq_true ok),World.unchanged _⟩
  | big n => exact ⟨_,_,.big,.big (of_decide_eq_true ok),World.unchanged _⟩
  | flag b => exact ⟨_,_,.flag,.flag,World.unchanged _⟩
  | null => exact ⟨_,_,.null,.null,World.unchanged _⟩
  | symbol => exact ⟨_,_,.symbol,.symbol,rfl,fun _ _ eq => ⟨eq,rfl⟩⟩
  | box n =>
    obtain ⟨h,ext⟩ := allocated r fn w
    exact ⟨_,_,.box,.box (of_decide_eq_true ok) h,ext⟩

inductive Evaluated (r : Realm) (fn : ObjectId) :
    World S → List Sample → List V → World S → Prop where
  | done {w : World S} : Evaluated r fn w [] [] w
  | more {w u t q x qs vs : _} : Supplied r fn w q x u → Evaluated r fn u qs vs t →
      Evaluated r fn w (q::qs) (x::vs) t

inductive Held (r : Realm) (fn : ObjectId) (w : World S) : List Sample → List V → Prop where
  | nil : Held r fn w [] []
  | cons {q x qs vs : _} : Backed r fn w q x → Held r fn w qs vs →
      Held r fn w (q::qs) (x::vs)

theorem Held.more (h : Held r fn w qs vs) (ext : w.extendsHeap t) : Held r fn t qs vs := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.more ext) ih

theorem evaluate (r : Realm) (fn : ObjectId) (w : World S) (ok : qs.all Sample.ok = true) :
    ∃ vs t, Evaluated r fn w qs vs t ∧ Held r fn t qs vs ∧ vs.length = qs.length ∧
      w.extendsHeap t := by
  induction qs generalizing w with
  | nil => exact ⟨_,_,.done,.nil,rfl,World.unchanged _⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨x,u,made,h,wu⟩ := supply r fn w ok.1
    obtain ⟨vs,t,rest,more,len,ut⟩ := ih u ok.2
    exact ⟨_,_,.more made rest,.cons (h.more ut) more,congrArg Nat.succ len,World.append wu ut⟩

end JsProof.Test262.TemporalMonthType
