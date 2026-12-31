import Test262TemporalMonthTypeCall

/-!
Model for-of using live length and element reads in the heap produced by preceding exceptions. Each step consumes the exact source sample paired with its stored value. Include the final length read and prove that all allocations persist.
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
variable {q : Sample} {qs : List Sample} {vs : List V}

open TemporalTypes (Available)
open IntrinsicOwn (Reads)

structure Program where
  samples : List Sample
  year : Nat
  form : Form
  deriving Lean.ToExpr

def check (p : Program) :=
  !p.samples.isEmpty && decide (p.samples.length ≤ Arrays.maxLength) &&
    p.samples.all Sample.ok && (Literal.integer p.year).safe && checkForm p.form

inductive Walked (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (b : Form) (a n : Nat) : World S → Nat → List Sample → List V → World S → Prop where
  | done {w : World S} : Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) →
      Walked strict r e fn b a n w n [] [] w
  | more {w u t i q x qs vs : _} :
      Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) → i < n →
      Reads w.heap a (indexKey i) x → Invoke strict r e fn b q x w u →
      Walked strict r e fn b a n u (i+1) qs vs t →
      Walked strict r e fn b a n w i (q::qs) (x::vs) t

theorem walk (strict : Bool) {b : Form} (env : Environment r e fn b.family w)
    (ok : checkForm b = true) (held : Held r fn w qs vs) (items : Available w a n i vs) :
    ∃ t, Walked strict r e fn b a n w i qs vs t ∧ w.extendsHeap t := by
  induction qs generalizing vs w i with
  | nil =>
    cases held
    have last : i = n := items.1
    rw [last]
    exact ⟨_,.done (items.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons q qs ih =>
    cases held with
    | @cons _ x _ tail hx rest =>
      obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
      have bound : i < n := by
        rw [← items.1,List.length_cons,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      obtain ⟨u,first,wu⟩ := invoke strict env ok hx
      obtain ⟨t,more,ut⟩ := ih (env.more wu) (rest.more wu) (items.next wu)
      exact ⟨_,.more len bound (get 0 x rfl) first more,World.append wu ut⟩

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (p : Program)
    (w t : World S) :=
  ∃ vs u v a, Evaluated r fn w p.samples vs u ∧
    TemporalTypes.Literal r u vs a v ∧ (Literal.integer p.year).Exact ∧
    Walked strict r e fn p.form a vs.length v 0 p.samples vs t

def Verified (strict : Bool) (p : Program) :=
  p.samples.isEmpty = false ∧ ∀ {S : Type} {r e fn} {w : World S},
    Environment r e fn p.form.family w →
      ∃ t, Executed strict r e fn p w t ∧ w.extendsHeap t

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true'] at ok
  refine ⟨ok.1.1.1.1,?_⟩
  intro S r e fn w env
  obtain ⟨vs,u,ev,held,len,wu⟩ := evaluate r fn w ok.1.1.2
  have bound : vs.length ≤ Arrays.maxLength := by rw [len]; exact of_decide_eq_true ok.1.1.1.2
  obtain ⟨a,v,made,items,uv⟩ := TemporalTypes.literal r u bound
  have wv := World.append wu uv
  obtain ⟨t,steps,vt⟩ := walk strict (env.more wv) ok.2 (held.more uv) items
  exact ⟨_,⟨_,_,_,_,ev,made,Literal.exact_value ok.1.2,steps⟩,World.append wv vt⟩

theorem realized {p : Program} (v : Verified strict p) :
    ∃ t, Executed strict TemporalDurationReject.Example.realm ⟨8,9⟩ 11
      p (initial p.form.family) t := by
  obtain ⟨t,h,_⟩ := v.2 (witness p.form.family)
  exact ⟨t,h⟩

end JsProof.Test262.TemporalMonthType
