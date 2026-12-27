import ObjectClassDefine
import ObjectCompoundProperty

/-!
Public fields, in two stages. First evaluate and convert every key in
source order. Then retain the initializer code without re-evaluating any
key. Static and instance evaluation preserve the relative order in each
partition. All abrupt completions retain prior heap changes.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ClassDefinition
open Values

open Compound (chain chain_iff Flow)
open Compound.Property (Hooks)
variable {S A : Type}

structure Field (A : Type) where
  isStatic : Bool
  name : A
  init : A
  deriving Repr, Lean.ToExpr

structure Pending (A : Type) where
  isStatic : Bool
  name : Key
  init : A
  deriving Repr

abbrev Eval (S A : Type) := Heap S → A → Option (Outcome S Value)
abbrev Start (S A : Type) := Heap S → ObjectId → A → Option (Outcome S Value)

def capture (hooks : Hooks S) (eval : Eval S A) (h : Heap S) :
    List (Field A) → Option (Outcome S (List (Pending A)))
  | [] => some (.normal [],h)
  | el::rest =>
    chain (eval h el.name) fun v t =>
      chain (Compound.Property.key hooks t v) fun k u =>
        chain (capture hooks eval u rest) fun ps w =>
          some (.normal (⟨el.isStatic,k,el.init⟩::ps),w)

def Names (hooks : Hooks S) (eval : Eval S A) (h : Heap S) :
    List (Field A) → Outcome S (List (Pending A)) → Prop
  | [],out => (.normal [],h) = out
  | el::rest,out =>
    Flow (eval h el.name) (fun v t =>
      Flow (Compound.Property.key hooks t v) fun k u =>
        Flow (capture hooks eval u rest) fun ps w result =>
          (.normal (⟨el.isStatic,k,el.init⟩::ps),w) = result) out

def writeField (h : Heap S) (id : ObjectId) (k : Key) (v : Value) :=
  install h id k (.fresh v)

def fill (start : Start S A) (id : ObjectId) (h : Heap S) :
    List (Pending A) → Option (Outcome S Unit)
  | [] => some (.normal (),h)
  | p::ps =>
    chain (start h id p.init) fun v t =>
      chain (writeField t id p.name v) fun _ u =>
        fill start id u ps

def stage (static_ : Bool) (start : Start S A) (id : ObjectId) (h : Heap S)
    (ps : List (Pending A)) :=
  fill start id h (ps.filter (fun p => p.isStatic == static_))

variable {hooks : Hooks S} {eval : Eval S A} {start : Start S A} {id : ObjectId}
  {h t u w : Heap S} {err : Value} {el : Field A} {p : Pending A}
  {xs : List (Field A)} {ps : List (Pending A)}

theorem capture_iff {out : Outcome S (List (Pending A))} :
    capture hooks eval h xs = some out ↔ Names hooks eval h xs out := by
  cases xs with
  | nil => exact ⟨Option.some.inj,congrArg some⟩
  | cons el rest =>
    rw [capture,Names]
    exact chain_iff fun _ _ _ => chain_iff fun _ _ _ => chain_iff fun _ _ _ =>
      ⟨Option.some.inj,congrArg some⟩

inductive Captured (hooks : Hooks S) (eval : Eval S A) :
    Heap S → List (Field A) → List (Pending A) → Heap S → Prop where
  | nil {h : Heap S} : Captured hooks eval h [] [] h
  | cons {el : Field A} {h t u w : Heap S} {xs : List (Field A)} {ps : List (Pending A)} :
    eval h el.name = some (.normal v,t) → Compound.Property.key hooks t v = some (.normal k,u) →
    Captured hooks eval u xs ps w →
    Captured hooks eval h (el::xs) (⟨el.isStatic,k,el.init⟩::ps) w

theorem captured_iff :
    capture hooks eval h xs = some (.normal ps,w) ↔ Captured hooks eval h xs ps w := by
  constructor
  · intro ok
    induction xs generalizing ps h with
    | nil => cases ok;exact .nil
    | cons el xs ih =>
      have valid := capture_iff.mp ok
      rw [Names] at valid
      cases valid with
      | normal name key =>
        cases key with
        | normal index tail =>
          cases tail with
          | normal done same => cases same;exact .cons name index (ih done)
  · intro ok
    induction ok with
    | nil => rfl
    | cons name index _ ih =>
      apply capture_iff.mpr
      rw [Names]
      exact .normal name (.normal index (.normal ih rfl))

theorem Captured.initializers (ok : Captured hooks eval h xs ps w) :
    xs.map (fun e => (e.isStatic,e.init)) = ps.map (fun e => (e.isStatic,e.init)) := by
  induction ok with
  | nil => rfl
  | cons _ _ _ ih => rw [List.map_cons,List.map_cons,ih]

theorem key_exception (failed : eval h el.name = some (.throwValue err,t)) :
    capture hooks eval h (el::xs) = some (.throwValue err,t) := by
  apply capture_iff.mpr
  rw [Names]
  exact .thrown failed

theorem initializer_exception (failed : start h id p.init = some (.throwValue err,t)) :
    fill start id h (p::ps) = some (.throwValue err,t) := by
  rw [fill,failed];rfl

end JsProof.Objects.ClassDefinition
