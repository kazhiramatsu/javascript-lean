import Test262ArrayCoercionConvert
import ObjectDelete

/-!
Calls resolve the actual property before entering ArrayUpdate, ArrayJoin
or the Array.prototype.toString dispatch. No method bypasses the shared
LengthOfArrayLike, read, write or conversion rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCoercion
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

def base := ArraySearch.ordinary inert (fun _ _ => none) offset

def commit (result : Outcome Book Bool) :=
  Outcome.map (fun _ => ()) (Deletion.enforce true result)

def ends : ArrayEdit.Ops Book where
  base := base
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none
  put h i k v := (Objects.set inert h i k v (.object i) h.nodes.length).map commit
  erase h i k := (Deletion.remove h i k).map commit

def joinOps : ArrayJoin.Ops Book := ⟨base,Strings.toText conversions⟩
def chars (s : Text) : V := .primitive (.text s)

def join (h : Memory) (i : Nat) (sep : V) : Option Reply :=
  (ArrayJoin.invoke joinOps h (.object i) sep 16).map (Outcome.map chars)

def dispatch : ArrayJoin.Dispatch Book where
  base := base
  callable := fun _ f => decide (f = .object joinFn)
  intrinsic := .object intrinsicText
  call h f r args := do
    let .object i := r | none
    guard (decide (f = .object joinFn) && args.isEmpty)
    join h i .undef

inductive Goal where
  | ends (m : ArrayEnds.Method)
  | join (arg : V)
  | text
  deriving Repr, Lean.ToExpr

def Goal.field : Goal → Key
  | .ends m => key (Op.ends m).name
  | .join _ => joinKey
  | .text => toStringKey

def Goal.fn : Goal → Nat
  | .ends m => (Op.ends m).id
  | .join _ => joinFn
  | .text => arrayText

def Goal.run (h : Memory) (i : Nat) : Goal → Option Reply
  | .ends m => ArrayUpdate.invoke ArrayCoercion.ends h ⟨.ends m,.object i,[]⟩ 16
  | .join sep => ArrayCoercion.join h i sep
  | .text => ArrayJoin.stringify dispatch h (.object i)

def call (h : Memory) (i : Nat) (g : Goal) : Option Reply := do
  guard (decide (Indexed.read h i g.field = some (.object g.fn)))
  g.run h i

def Goal.Evaluated (h : Memory) (i : Nat) (out : Reply) : Goal → Prop
  | .ends m => ∃ n, ArrayUpdate.Executes ArrayCoercion.ends h ⟨.ends m,.object i,[]⟩ out n ∧ n ≤ 16
  | .join sep => ∃ raw n, ArrayJoin.Executes joinOps h (.object i) sep raw n ∧
      n ≤ 16 ∧ raw.map chars = out
  | .text => ArrayJoin.Stringifies dispatch h (.object i) out

def Called (h : Memory) (i : Nat) (g : Goal) (out : Reply) :=
  Get inert h i g.field (.object i) h.nodes.length (.normal (.object g.fn),h) ∧
    g.Evaluated h i out

theorem joined {h : Memory} {i : Nat} {sep : V} {out : Reply}
    (ok : join h i sep = some out) : Goal.Evaluated h i out (.join sep) := by
  obtain ⟨raw,e,eq⟩ := Assign.map_some ok
  obtain ⟨n,ran,work⟩ := ArrayJoin.invoke_iff.mp e
  exact ⟨raw,n,ran,work,eq⟩

theorem called {h : Memory} {i : Nat} {g : Goal} {out : Reply} (ok : call h i g = some out) :
    Called h i g out := by
  obtain ⟨_,got,ran⟩ := unpack ok
  refine ⟨Indexed.get_data (of_decide_eq_true (guarded got)) inert,?_⟩
  cases g with
  | ends => exact ArrayUpdate.invoke_iff.mp ran
  | join => exact joined ran
  | text => exact ArrayJoin.stringify_iff.mp ran

theorem dispatch_join {h : Memory} {i : Nat} {out : Reply}
    (found : Get inert h i joinKey (.object i) h.nodes.length (.normal (.object joinFn),h))
    (ok : ArrayJoin.Stringifies dispatch h (.object i) out) :
    Goal.Evaluated h i out (.join .undef) := by
  have getJoin : dispatch.base.get h i joinKey = some (.normal (.object joinFn),h) :=
    get_iff.mp found
  have ran := ArrayJoin.stringify_iff.mpr ok
  rw [ArrayJoin.after_get (i:=i) (t:=h) rfl getJoin] at ran
  exact joined ran
end JsProof.Test262.ArrayCoercion
