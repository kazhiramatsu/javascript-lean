import Test262LegacyAccessorsCall

/-!
The accessor checks only request enumerable and configurable. They
neither read the getter nor test writability. The helper's delete must
succeed and remove the live property. Snapshot fields remain distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

def Verified (h : World) (x : String) (k : Key) (wanted : List (Key × V)) (t : World) : Prop :=
  wanted = flags ∧ ∃ id o g s after final,
    bindingValue h x = some (.object id) ∧ ordinaryPath h id h.nodes.length = true ∧
    h.node id = some o ∧ o.own k = some (.accessor g s true true) ∧
    Properties.Enumerates h id k ∧
    Properties.delete h id k = some (.normal true,after) ∧
    t = record after (.verified id k) ∧ t.node id = some final ∧ final.own k = none

variable {h t : World} {x : String} {k : Key} {wanted : List (Key × V)}

theorem verify_iff : verify h x k wanted = some t ↔ Verified h x k wanted t := by
  unfold verify
  constructor
  · intro ok
    obtain ⟨_,fields,ok⟩ := unpack ok
    refine ⟨of_decide_eq_true (guarded fields),?_⟩
    cases k with
    | symbol => cases ok
    | string s =>
      obtain ⟨v,binding,ok⟩ := unpack ok
      cases v with
      | object id =>
        obtain ⟨_,ordinary,ok⟩ := unpack ok
        obtain ⟨o,node,ok⟩ := unpack ok
        cases own : o.own (.string s) with
        | none => rw [own] at ok; cases ok
        | some d =>
          rw [own] at ok
          cases d with
          | data => cases ok
          | accessor get set e c =>
            cases e with
            | false => cases ok
            | true =>
              cases c with
              | false => cases ok
              | true =>
                obtain ⟨deleted,next,absent⟩ := Properties.delete_present node own rfl
                obtain ⟨out,removed,ok⟩ := unpack ok
                cases Option.some.inj (deleted.symm.trans removed)
                cases ok
                exact ⟨id,o,get,set,_,_,binding,guarded ordinary,node,own,.own node own rfl,
                  deleted,rfl,next,absent⟩
      | _ => cases ok
  · rintro ⟨rfl,id,o,g,s,after,final,binding,ordinary,node,own,enumerates,deleted,rfl,_⟩
    cases k with
    | symbol =>
      cases enumerates with
      | parent other missing =>
        cases Option.some.inj (node.symm.trans other)
        rw [own] at missing
        cases missing
    | string =>
      refine repack (x := ()) ?_ (repack binding (repack (x := ()) ?_ (repack node ?_)))
      · rw [decide_eq_true (rfl : flags = flags)]; rfl
      · rw [ordinary]; rfl
      · rw [own]; exact repack deleted rfl
end JsProof.Test262.LegacyAccessors
