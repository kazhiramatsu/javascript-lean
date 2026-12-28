import Test262FunctionReturnRun
import Test262VariableGlobalStore
import Test262VariableHoistReadback

/-!
GlobalDeclarationInstantiation and the analogous local selection operate on the last declaration of each name. Uninitialized var declarations retain the selected function. Only the selected function allocates a fresh pair of object identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionResolution
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter setup declare invoke bodyAt World Closure)
open VariableGlobal (value global store erase world)
open VariableHoist (populate allocate reserve)

namespace Last

variable {A : Type}

/-- Projection to one binding. Examine the tail first, selecting at
most one declaration regardless of the number of duplicate names. -/
def select (name : String) : List (String × A) → Option A
  | [] => none
  | (x,d)::rest =>
    match select name rest with
    | some result => some result
    | none => if name = x then some d else none

inductive NoName (name : String) : List (String × A) → Prop
  | empty : NoName name []
  | next : name ≠ x → NoName name tail → NoName name ((x,d)::tail)

theorem absent {name : String} {ds : List (String × A)} :
    select name ds = none ↔ NoName name ds := by
  induction ds with
  | nil => exact ⟨fun _ => .empty, fun _ => rfl⟩
  | cons hd rest ih =>
    obtain ⟨x,d⟩ := hd
    constructor
    · intro h
      cases eq : select name rest with
      | some v => rw [select,eq] at h; cases h
      | none =>
        exact .next (by intro e; rw [select,eq] at h; cases e; simp at h) (ih.mp eq)
    · intro ok
      cases ok with
      | next missing tail =>
        rw [select,ih.mpr tail]
        exact ite_eq_right missing

theorem latest {name : String} {v : A} {ds : List (String × A)} :
    select name ds = some v ↔
      ∃ before after, ds = before ++ (name,v)::after ∧ NoName name after := by
  constructor
  · intro h
    induction ds with
    | nil => cases h
    | cons hd tail ih =>
      obtain ⟨x,d⟩ := hd
      cases eq : select name tail with
      | some a =>
        rw [select,eq] at h
        cases h
        obtain ⟨pre,post,rfl,miss⟩ := ih eq
        exact ⟨(x,d)::pre,post,rfl,miss⟩
      | none =>
        rw [select,eq] at h
        change (if name = x then some d else none) = some v at h
        split at h
        · rename_i same
          cases same
          cases h
          exact ⟨[],tail,rfl,absent.mp eq⟩
        · cases h
  · rintro ⟨pre,post,rfl,miss⟩
    induction pre with
    | nil =>
      change select name ((name,v)::post) = some v
      rw [select,absent.mpr miss]
      exact ite_eq_left rfl
    | cons hd rest ih =>
      obtain ⟨x,d⟩ := hd
      rw [List.cons_append,select,ih]

theorem last (name : String) (v : A) (ds) : select name (ds ++ [(name,v)]) = some v :=
  latest.mpr ⟨_,[],rfl,.empty⟩

def create (strict : Bool) (name : String) (ds : List (String × V)) (vars : List Objects.Key) :
    Option World := do
  let v ← select name ds
  let (i,t) := declare (FunctionNew.base {}) name ⟨.constant v,strict,[]⟩
  let g := populate false (store name (.object i)) vars
  pure {t with extra := {t.extra with globals := g}}

def resolve (h : World) (name : String) : Option ObjectId := do
  let .object i ← value h.extra.globals (.name name) | none
  pure i

def call (h : World) (name : String) := do invoke h (← resolve h name) []

theorem survives {name v ds} (picked : select name ds = some v) (strict vars) :
    ∃ h, create strict name ds vars = some h ∧
      h.nodes.length = 6 ∧
      h.extra.globals.own (key name) = some (.data (.object 5) true true false) ∧
      resolve h name = some 5 ∧ call h name = some v := by
  let t := (declare (FunctionNew.base {}) name ⟨.constant v,strict,[]⟩).2
  let g := populate false (store name (.object 5)) vars
  let h := {t with extra := {t.extra with globals := g}}
  have old : (store name (.object 5)).own (key name) = some (.data (.object 5) true true false) :=
    Objects.Object.own_put ..
  have kept : g.own (key name) = some (.data (.object 5) true true false) :=
    VariableHoist.retained old false vars
  have got : resolve h name = some 5 := by
    have read : value g (.name name) = some (.object 5) := by
      unfold value
      rw [VariableGlobal.same_target]
      change (match g.own (key name) with | some (.data v ..) => some v | _ => none) = _
      rw [kept]
    exact repack read rfl
  exact ⟨h,repack picked rfl,rfl,kept,got,repack got rfl⟩

end Last

end JsProof.Test262.FunctionResolution
