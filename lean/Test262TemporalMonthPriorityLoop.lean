import Test262TemporalMonthPriorityBody

/-!
forEach captures the array length once. Before running each callback prove the property is present and perform its actual Get in the heap resulting from all prior callbacks.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {s : Text} {fault : Fault}

open TemporalFactoryOption (Dense dense)

def value (s : Text) : V := .primitive (.text s)

def active (f : Family) (ops : List Action) (s : Text) :=
  validate f {code := some s} ops

inductive Visit (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (f : Family) (a n : Nat) (ops : List Action) :
    World S → Nat → List Text → World S → Prop where
  | done {w : World S} : Visit strict r e fn f a n ops w n [] w
  | cons {w i o s u rest t : _} : i < n →
      w.heap.node a = some o → o.own (indexKey i) = some (.data (value s) true true true) →
      Reads w.heap a (indexKey i) (value s) →
      Body strict r e fn f {code := some s} w ops u →
      Visit strict r e fn f a n ops u (i+1) rest t →
      Visit strict r e fn f a n ops w i (s::rest) t

theorem visit (strict : Bool) (c : Context r e fn f w) {ops : List Action} {codes : List Text}
    (h : Dense w a n i (codes.map value)) (ok : codes.all (active f ops) = true) :
    ∃ t, Visit strict r e fn f a n ops w i codes t ∧ w.extendsHeap t := by
  induction codes generalizing w i with
  | nil =>
    have last : i = n := h.size
    rw [last]
    exact ⟨_,.done,World.unchanged _⟩
  | cons x rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons] at h
    obtain ⟨o,node,prop⟩ := h.own 0 (value x) rfl
    obtain ⟨u,step,wu⟩ := body strict c (env := {code := some x}) (as := ops) ok.1
    obtain ⟨t,more,ut⟩ := ih (c.more wu) (h.next wu) ok.2
    have bound : i < n := by
      rw [← h.size,List.length_cons,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    exact ⟨_,.cons bound node prop (IntrinsicOwn.reads node prop) step more,World.append wu ut⟩

def Loop (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (f : Family) (codes : List Text) (ops : List Action) (w t : World S) :=
  ∃ a u, TemporalTypes.Literal r w (codes.map value) a u ∧
    Reads u.heap a lengthKey (.primitive (.number (.ofNat codes.length))) ∧
    Visit strict r e fn f a codes.length ops u 0 codes t

def checkLoop (f : Family) (codes : List Text) (ops : List Action) :=
  !codes.isEmpty && !ops.isEmpty && decide (codes.length ≤ Arrays.maxLength) &&
    codes.all (active f ops)

theorem loop (strict : Bool) (c : Context r e fn f w) {ops : List Action} {codes : List Text}
    (ok : checkLoop f codes ops = true) :
    ∃ t, Loop strict r e fn f codes ops w t ∧ w.extendsHeap t := by
  rw [checkLoop,Bool.and_eq_true,Bool.and_eq_true] at ok
  have bound : (codes.map value).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact of_decide_eq_true ok.1.2
  obtain ⟨a,u,made,items,wu⟩ := TemporalTypes.literal r w bound
  have length := (items.2 _ (World.unchanged _)).1
  have h := dense made bound
  rw [List.length_map] at length h
  obtain ⟨t,run,ut⟩ := visit strict (c.more wu) h ok.2
  exact ⟨_,⟨a,u,made,length,run⟩,World.append wu ut⟩

end JsProof.Test262.TemporalMonthPriority
