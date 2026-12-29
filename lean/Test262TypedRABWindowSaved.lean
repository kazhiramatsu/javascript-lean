import Test262TypedRABWindowExecution

/-!
A binding for a slice carries its immutable bytes, not the source
array. A subarray binding carries a live region, not an old length.
Read-before-initialization and repeated const declarations are rejected.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Window (Method Span)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected normalize emitted cells)
open IteratorStable (Module Action Part Grammar)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat name throwing)
open TypedSpeciesDefault (fresh)

inductive Binding where
  | copy (value : Output)
  | view (region : Region)

inductive Kind where
  | copy (values : List Datum)
  | view
  deriving DecidableEq

abbrev Locals := Name → Option Binding
abbrev Names := Name → Option Kind

def blank : Name → Option α := fun _ => none

def install (env : Name → Option α) (x : Name) (v : α) :=
  fun y => if y = x then some v else env y

def slot (q : Query) : Kind :=
  match q.method with
  | .slice => .copy q.want
  | .subarray => .view

def binding (q : Query) (r : Region) (s : Buffer) (e : Element) (b : Block) : Binding :=
  match q.method with
  | .slice => .copy (output r (cut q r s) e b .slice)
  | .subarray => .view (sub r (cut q r s))

def legal (m : Names) : List (Action Query) → Bool
  | [] => true
  | .mutate _::rest => legal m rest
  | .observe q::rest =>
    match q.use with
    | .save => (m q.view).isNone && legal (install m q.view (slot q)) rest
    | .savedValues => decide (m q.view = some (.copy q.want)) && legal m rest
    | .savedLength _ => decide (m q.view = some .view) && legal m rest
    | _ => legal m rest

inductive Associated (r : Region) (le : Bool) : Option Kind → Option Binding → Prop where
  | empty : Associated r le none none
  | copy : o.resizable = false → Equal o le xs →
      Associated r le (some (.copy xs)) (some (.copy o))
  | view : Associated r le (some .view) (some (.view r))

def Aligned (vs : Views) (le : Bool) (m : Names) (env : Locals) :=
  ∀ x, Associated (vs.get x) le (m x) (env x)

variable {s : Buffer} {r : Region} {e : Element} {le : Bool} {b : Block}
  {q : Query} {vs : Views} {m : Names} {env : Locals}

theorem saved (good : Performed q r s e le b)
    (check : (decide (q.method = Method.slice) ||
      sameRegion (sub r (cut q r s)) r) = true) :
    Associated r le (some (slot q)) (some (binding q r s e b)) := by
  unfold slot binding
  cases tag : q.method with
  | slice =>
    have read := good.result
    rw [tag] at read
    exact .copy rfl read
  | subarray =>
    rw [tag] at check
    have eq := same_region (show sameRegion (sub r (cut q r s)) r = true from check)
    dsimp only
    rw [eq]
    exact .view

theorem inserted {v : Binding} (old : Aligned vs le m env)
    (ok : Associated (vs.get q.view) le (some (slot q)) (some v)) :
    Aligned vs le (install m q.view (slot q)) (install env q.view v) := by
  intro x
  by_cases same : x = q.view
  · subst x
    rw [install,install,ite_eq_left rfl,ite_eq_left rfl]
    exact ok
  · rw [install,install,ite_eq_right same,ite_eq_right same]
    exact old x

theorem free {x : Name} (old : Aligned vs le m env) (empty : (m x).isNone = true) :
    env x = none := by
  have ok := old x
  generalize env x = entry at ok ⊢
  cases known : m x with
  | none => rw [known] at ok;cases ok;rfl
  | some => rw [known] at empty;cases empty

theorem retained {x : Name} {xs : List Datum}
    (old : Aligned vs le m env) (known : m x = some (.copy xs)) :
    ∃ o, env x = some (.copy o) ∧ o.resizable = false ∧ Equal o le xs := by
  have ok := old x
  generalize env x = entry at ok ⊢
  rw [known] at ok
  cases ok with
  | copy fixed same => exact ⟨_,rfl,fixed,same⟩

theorem live {x : Name} (old : Aligned vs le m env) (known : m x = some .view) :
    env x = some (.view (vs.get x)) := by
  have ok := old x
  generalize env x = entry at ok ⊢
  rw [known] at ok
  cases ok;rfl
end JsProof.Test262.TypedRABWindow
