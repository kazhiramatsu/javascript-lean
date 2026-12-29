import Test262ArrayHiddenIndexRead
import ObjectDelete

/-!
Create an array element on Array.prototype, then define an own element
on an empty array inheriting from it. Only the own validation rule is
used. Deleting the prototype element afterwards keeps its new length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrototypePair
open Values Objects
open Objects.Arrays
open EnumerateOwnFlag (fresh standard)
open Objects.Properties (Field)
open ArrayLengthRestore (Memory)

def hooks : Objects.Properties.Hooks Unit :=
  ⟨ArraySize.inert,fun _ i => i == 7 || i == 8 || i == 9⟩

def withConfig (o : Object) (b : Bool) :=
  o.put Field.configurable.key (.fresh (.primitive (.flag b)))

def base (access : Bool) (v : Nat) : Object :=
  let attrs := if access then fresh.put Field.getter.key (.fresh (.object 7))
    else fresh.put Field.value.key (.fresh (Barrier.value v))
  withConfig attrs true

def ownAttrs (access : Bool) : Object :=
  let attrs := if access then (fresh.put Field.getter.key (.fresh (.object 8))).put
    Field.setter.key (.fresh (.object 9)) else fresh
  withConfig attrs false

def initial (access : Bool) (v : Nat) : Memory :=
  ⟨[standard,Arrays.build (some 6) 0 [],base access v,ownAttrs access,{},{},
    Arrays.build (some 0) 0 [],{},{},{}],()⟩

def setup (access : Bool) (v i : Nat) : Option Memory := do
  let h ← IndexEntry.apply hooks 4 (initial access v) 6 (Assign.indexKey i) (.descriptor 2)
  IndexEntry.apply hooks 4 h 1 (Assign.indexKey i) (.descriptor 3)

def Built (access : Bool) (v i : Nat) (h : Memory) : Prop :=
  ∃ t, IndexEntry.Applied hooks 4 (initial access v) 6 (Assign.indexKey i) (.descriptor 2) t ∧
    IndexEntry.Applied hooks 4 t 1 (Assign.indexKey i) (.descriptor 3) h

theorem setup_iff {access v i h} : setup access v i = some h ↔ Built access v i h := by
  constructor
  · intro ok
    obtain ⟨t,base,own⟩ := Assign.bind_some_iff.mp ok
    exact ⟨t,IndexEntry.apply_iff.mp base,IndexEntry.apply_iff.mp own⟩
  · rintro ⟨t,base,own⟩
    exact Assign.bind_some_iff.mpr ⟨t,IndexEntry.apply_iff.mpr base,IndexEntry.apply_iff.mpr own⟩

def cleanup (h : Memory) (i : Nat) : Option Memory := do
  let o ← h.node 6
  guard (decide (lengthOf o = some (i+1,true)))
  let (.normal true,t) ← Deletion.remove h 6 (Assign.indexKey i) | none
  let next ← t.node 6
  guard (decide (lengthOf next = some (i+1,true)))
  return t

def Clean (h : Memory) (i : Nat) (t : Memory) : Prop :=
  Deletion.Removed h 6 (Assign.indexKey i) (.normal true,t) ∧
    (∀ strict, Deletion.enforce strict (.normal true,t) = (.normal true,t)) ∧
    t.node 1 = h.node 1 ∧
    ∃ o next, h.node 6 = some o ∧ t.node 6 = some next ∧
      lengthOf o = some (i+1,true) ∧ lengthOf next = some (i+1,true) ∧
      next.own (Assign.indexKey i) = none ∧
      ∀ q, q ≠ Assign.indexKey i → next.own q = o.own q

theorem clean {h i t} (ok : cleanup h i = some t) : Clean h i t := by
  obtain ⟨o,hit,step⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨old,step⟩ := DescriptorScripts.guard_then.mp step
  obtain ⟨⟨v,z⟩,out,rest⟩ := Assign.bind_some_iff.mp step
  cases v with
  | normal b =>
    cases b with
    | false => cases rest
    | true =>
      obtain ⟨next,node,tail⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨len,done⟩ := DescriptorScripts.guard_then.mp tail
      cases done
      have deleted := Deletion.remove_iff.mp out
      obtain ⟨a,b,before,after,gone,_,_,frame⟩ := deleted.gone
      rw [hit] at before
      rw [node] at after
      cases before
      cases after
      exact ⟨deleted,fun _ => rfl,(deleted.frame (other:=1) (by decide)).1,
        o,next,hit,node,of_decide_eq_true old,of_decide_eq_true len,gone,frame⟩
  | _ => cases rest

end JsProof.Test262.ArrayPrototypePair
