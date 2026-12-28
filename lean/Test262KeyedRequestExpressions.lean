import Test262KeyedRequestEvents

/-!
Resolve the receiver and its actual method before either argument.
The staged call includes both argument effects. Its continuation uses
exactly the post-state guaranteed by the insertion rules.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRequest
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)


def stage (s : State) (q : Request) : Option (Keyed.Insert.Request × State) := do
  let id ← KeyedTable.bound s.data q.name
  let site ← KeyedInsert.select s.data id q.op
  let (k,t) ← leaf s q.keyExpr
  let (a,z) ← argument t q.argument
  return (⟨site.owner,q.op,.object id,k,a⟩,z)

def Staged (s : State) (q : Request) (u : Keyed.Insert.Request) (z : State) : Prop :=
  ∃ id site k t a, ObjectBox.lookup s.data.heap q.name = some (.object id) ∧
    KeyedInsert.Selected s.data id q.op site ∧ leaf s q.keyExpr = some (k,t) ∧
    argument t q.argument = some (a,z) ∧ u = ⟨site.owner,q.op,.object id,k,a⟩

def eval (s : State) : Expr → Option Response
  | .base e => do
    let (v,t) ← KeyedTable.base s.data e
    return (.normal v,{s with data := t})
  | .method x c => do
    let i ← KeyedTable.bound s.data x
    let (r,t) ← KeyedTable.call s.data i c
    return (r,{s with data := t})
  | .insert q => do
    let (u,t) ← stage s q
    let out ← Keyed.Insert.run methods t u
    return (out.result,out.store)

def Evaluated (s : State) (e : Expr) (r : Reply) (z : State) : Prop :=
  match e with
  | .base e => ∃ v t, KeyedTable.Started s.data v t e ∧ r = .normal v ∧ z = {s with data := t}
  | .method x c => ∃ i t, ObjectBox.lookup s.data.heap x = some (.object i) ∧
      KeyedTable.Called s.data i c r t ∧ z = {s with data := t}
  | .insert q => ∃ u t out, Staged s q u t ∧ Keyed.Insert.Executes methods t u out ∧
      Events t u out ∧ r = out.result ∧ z = out.store

def normal (s : State) (e : Expr) : Option (V × State) := do
  let (.normal v,z) ← eval s e | none
  return (v,z)

variable {s t z : State} {e : Expr} {v : V} {r : Reply} {q : Request} {u : Keyed.Insert.Request}

theorem stage_iff : stage s q = some (u,z) ↔ Staged s q u z := by
  constructor
  · intro ok
    obtain ⟨_,bound,more⟩ := unpack ok
    obtain ⟨_,found,more⟩ := unpack more
    obtain ⟨⟨_,_⟩,key,more⟩ := unpack more
    obtain ⟨⟨_,_⟩,arg,done⟩ := unpack more
    cases done
    exact ⟨_,_,_,_,_,KeyedTable.bound_iff.mp bound,KeyedInsert.select_iff.mp found,key,arg,rfl⟩
  · rintro ⟨_,_,_,_,_,bound,found,key,arg,rfl⟩
    exact repack (KeyedTable.bound_iff.mpr bound)
      (repack (KeyedInsert.select_iff.mpr found) (repack key (repack arg rfl)))

theorem eval_iff : eval s e = some (r,z) ↔ Evaluated s e r z := by
  cases e <;> constructor
  · intro ok
    obtain ⟨⟨_,_⟩,base,done⟩ := unpack ok
    cases done
    exact ⟨_,_,KeyedTable.base_iff.mp base,rfl,rfl⟩
  · rintro ⟨_,_,base,rfl,rfl⟩
    exact repack (KeyedTable.base_iff.mpr base) rfl
  · intro ok
    obtain ⟨_,bound,more⟩ := unpack ok
    obtain ⟨⟨_,_⟩,invoked,done⟩ := unpack more
    cases done
    exact ⟨_,_,KeyedTable.bound_iff.mp bound,KeyedTable.call_iff.mp invoked,rfl⟩
  · rintro ⟨_,_,bound,invoked,rfl⟩
    exact repack (KeyedTable.bound_iff.mpr bound) (repack (KeyedTable.call_iff.mpr invoked) rfl)
  · intro ok
    obtain ⟨⟨_,_⟩,ready,more⟩ := unpack ok
    obtain ⟨_,invoked,done⟩ := unpack more
    cases done
    have ran := Keyed.Insert.run_iff.mp invoked
    exact ⟨_,_,_,stage_iff.mp ready,ran,events ran,rfl,rfl⟩
  · rintro ⟨_,_,_,ready,invoked,_,rfl,rfl⟩
    exact repack (stage_iff.mpr ready) (repack (Keyed.Insert.run_iff.mpr invoked) rfl)

theorem normal_iff : normal s e = some (v,z) ↔ Evaluated s e (.normal v) z := by
  constructor
  · intro ok
    obtain ⟨⟨r,_⟩,ran,done⟩ := unpack ok
    cases r <;> cases done
    exact eval_iff.mp ran
  · intro ok
    exact repack (eval_iff.mpr ok) rfl
end JsProof.Test262.KeyedRequest
