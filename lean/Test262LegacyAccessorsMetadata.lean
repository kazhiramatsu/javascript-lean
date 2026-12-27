import Test262LegacyAccessorsRun

/-!
Each metadata-only Script has one property probe in the initial realm.
Specify the descriptor, the helper's distinct trial value and its actual
readback, restoration and final deletion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

structure Probe where
  id : ObjectId
  old : V
  trial : V
  writable : Bool
  showValue : Bool
  deriving Repr, Lean.ToExpr

def Probe.fields (p : Probe) : List (Key × V) :=
  [(key "enumerable", flag false), (key "writable",flag p.writable),
    (key "configurable",flag true)] ++ if p.showValue then [(key "value",p.old)] else []

def Metadata.request (d : Metadata) : Option Probe := do
  let proto ← initial.node Brand.ordinary.prototype
  match d.base with
  | .prototype =>
    let m ← methods.find? fun m => decide (d.k = key m.name)
    return ⟨Brand.ordinary.prototype,.object (methodId m),str "unlikelyValue",true,false⟩
  | .method m =>
    guard (decide (proto.own (key m.name) = some (.data (.object (methodId m)) true false true)))
    if d.k = key "name" then
      return ⟨methodId m,str m.name,str "unlikelyValue",false,true⟩
    guard (decide (d.k = key "length"))
    return ⟨methodId m,num m.arity,num (m.arity-1),false,true⟩

def Metadata.checked (d : Metadata) : Option Probe := do
  let p ← d.request
  guard (decide (d.expected = p.fields))
  let o ← initial.node p.id
  guard (decide (o.own d.k = some (.data p.old p.writable false true)))
  guard (decide (p.old ≠ p.trial))
  return p

def Metadata.Success (d : Metadata) : Prop :=
  ∃ p after, d.request = some p ∧ d.expected = p.fields ∧ p.old ≠ p.trial ∧
    Properties.Probed call initial p.id d.k p.old p.trial p.writable after

theorem present {α : Type} {r : Option α} : r.isSome = true ↔ ∃ v, r = some v := by
  cases r with
  | none =>
    constructor
    · intro ok; cases ok
    · rintro ⟨_,bad⟩; cases bad
  | some v => exact ⟨fun _ => ⟨v,rfl⟩,fun _ => rfl⟩

theorem metadata_iff {d : Metadata} : d.checked.isSome = true ↔ d.Success := by
  rw [present]
  constructor
  · rintro ⟨p,ok⟩
    rw [Metadata.checked] at ok
    obtain ⟨q,request,ok⟩ := unpack ok
    obtain ⟨_,fields,ok⟩ := unpack ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨_,own,ok⟩ := unpack ok
    obtain ⟨_,diff,_⟩ := unpack ok
    have ne := of_decide_eq_true (guarded diff)
    obtain ⟨after,probed⟩ := Properties.probed call node (of_decide_eq_true (guarded own)) ne
    exact ⟨q,after,request,of_decide_eq_true (guarded fields),ne,probed⟩
  · rintro ⟨p,after,request,wanted,ne,probed⟩
    obtain ⟨o,_,_,_,node,own,_⟩ := probed
    refine ⟨p,?_⟩
    rw [Metadata.checked]
    refine repack request (repack (x := ()) ?_ (repack node
      (repack (x := ()) ?_ (repack (x := ()) ?_ rfl))))
    · rw [decide_eq_true wanted]; rfl
    · rw [decide_eq_true own]; rfl
    · rw [decide_eq_true ne]; rfl
end JsProof.Test262.LegacyAccessors
