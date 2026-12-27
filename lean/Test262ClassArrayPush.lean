import Test262ClassArrayResize

/-!
Array.prototype.push with a single primitive argument. Ordinary Get
selects the inherited builtin. The exotic indexed write grows length
before the method performs its final explicit length assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassArray
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assign (indexKey lengthKey)

def push (h : World) (x : String) (v : V) : Option World := do
  let .object id ← ObjectBox.lookup h x | none
  let fn ← ObjectBox.read h id (key "push")
  guard (decide (fn = .object pushId))
  let o ← h.node id
  let (n,true) ← Arrays.lengthOf o | none
  let t ← ObjectBox.push h x v
  resized t id (n+1)

def Pushed (h : World) (x : String) (v : V) (z : World) :=
  ∃ id o n t, ObjectBox.lookup h x = some (.object id) ∧ Data h id (key "push") (.object pushId) ∧
    h.node id = some o ∧ Arrays.lengthOf o = some (n,true) ∧
    ObjectBox.Step h (.push x v) t ∧ Resized t id (n+1) z

variable {h z : World} {x : String} {v : V}

theorem push_iff : push h x v = some z ↔ Pushed h x v z := by
  constructor
  · intro ok
    obtain ⟨receiver,ref,ok⟩ := unpack ok
    cases receiver with
    | object id =>
      obtain ⟨_,get,ok⟩ := unpack ok
      obtain ⟨_,known,ok⟩ := unpack ok
      rw [of_decide_eq_true (guarded known)] at get
      obtain ⟨_,node,ok⟩ := unpack ok
      obtain ⟨⟨_,w⟩,length,ok⟩ := unpack ok
      cases w with
      | false => cases ok
      | true =>
        obtain ⟨_,wrote,final⟩ := unpack ok
        exact ⟨_,_,_,_,ref,data_iff.mp get,node,length,wrote,resized_iff.mp final⟩
    | _ => cases ok
  · rintro ⟨_,_,_,_,ref,get,node,length,wrote,final⟩
    exact repack ref (repack get.1 (repack (x := ()) (by rw [decide_eq_true rfl];rfl)
      (repack node (repack length (repack wrote (resized_iff.mpr final))))))

theorem Pushed.extends_by_one (ok : Pushed h x v z) :
    ∃ i n o grown after, ∃ t : World,
      h.node i = some o ∧ Arrays.lengthOf o = some (n,true) ∧
      t.node i = some grown ∧ grown.own (indexKey n) = some (.fresh v) ∧
      Arrays.lengthOf grown = some (n+1,true) ∧ z.node i = some after ∧
      after.own (indexKey n) = some (.fresh v) ∧ Arrays.lengthOf after = some (n+1,true) := by
  obtain ⟨i,o,n,t,ref,_,node,length,wrote,final⟩ := ok
  obtain ⟨_,_,_,_,same,source,old,present,slot,larger,_⟩ := wrote.alias_write
  cases Option.some.inj (same.symm.trans ref)
  cases Option.some.inj (source.symm.trans node)
  cases Option.some.inj (old.symm.trans length)
  have small : n < Arrays.maxLength := final.2.1
  obtain ⟨_,_,_,seen,_,last,size,frame,_⟩ := final.effect
  cases Option.some.inj (seen.symm.trans present)
  have retained : Arrays.eligible (n+1) (indexKey n) = false := by
    rw [Arrays.eligible,Arrays.indexKey_parses small]
    exact decide_eq_false (Nat.not_succ_le_self n)
  exact ⟨_,_,_,_,_,t,node,length,present,slot,larger,last,
    (frame _ (Arrays.indexKey_not_length small) retained).trans slot,size⟩
end JsProof.Test262.ClassArray
