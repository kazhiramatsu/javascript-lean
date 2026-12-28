import ObjectCopyOrder
import ObjectProxyAssign

/-!
Every successful object copy visits precisely the retained descriptor keys in the order returned by the source. The read list is exactly the enumerable subsequence. Each read immediately precedes a successful write of that same value to the same key. No assumption about mutation by the source or the size of the key sequence is needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralCopy
open Objects
open Objects.Assign

inductive Ordered (i j : ObjectId) : List Key → List Event → Prop where
  | nil : Ordered i j [] []
  | skip {k ks es} {d : Option Descriptor} (hidden : d.any Descriptor.enumerable = false)
      (tail : Ordered i j ks es) :
      Ordered i j (k::ks) (.own j k (.normal d)::es)
  | copied {k ks es v} {d : Option Descriptor} (visible : d.any Descriptor.enumerable = true)
      (tail : Ordered i j ks es) :
      Ordered i j (k::ks) (.own j k (.normal d)::.read j k (.normal v)::
        .write i k v (.normal true)::es)

variable {S D : Type} {ops : Ops S} {h t : Heap S} {es : List Event} {i j : ObjectId}

theorem normal_step {req : Request D} {k : D → Plan Unit}
    (ok : (Plan.step req k).run ops h = some ⟨.normal (),t,es⟩) :
    ∃ x u tail, es = req.record (.normal x)::tail ∧ req.invoke ops h = some (.normal x,u) ∧
      (k x).run ops u = some ⟨.normal (),t,tail⟩ := by
  rw [Plan.run] at ok
  cases hit : req.invoke ops h with
  | none => rw [hit] at ok; cases ok
  | some pair =>
    obtain ⟨r,u⟩ := pair
    rw [hit] at ok
    cases r with
    | normal x =>
      obtain ⟨⟨_,_,_⟩,rest,final⟩ := Assign.map_some ok
      cases final
      exact ⟨x,u,_,rfl,rfl,rest⟩
    | _ => cases ok

theorem traversal {ks}
    (ok : (each (copyKey i j) ks).run ops h = some ⟨.normal (),t,es⟩) :
    Ordered i j ks es := by
  induction ks generalizing h es with
  | nil => cases ok; exact .nil
  | cons k ks ih =>
    rw [each,copyKey,Plan.bind] at ok
    obtain ⟨d,u,_,rfl,_,tail⟩ := normal_step ok
    cases shown : d.any Descriptor.enumerable with
    | false =>
      rw [afterOwn,shown,ite_eq_right Bool.false_ne_true,Plan.bind] at tail
      exact .skip shown (ih tail)
    | true =>
      rw [afterOwn,shown,ite_eq_left rfl,Plan.bind] at tail
      obtain ⟨_,_,_,rfl,_,read⟩ := normal_step tail
      rw [Plan.bind] at read
      obtain ⟨b,_,_,rfl,_,write⟩ := normal_step read
      cases b with
      | true => exact .copied shown (ih write)
      | false => cases write

theorem sequence {excluded}
    (ok : Copy.Copies ops h i (.object j) excluded ⟨.normal (),t,es⟩) :
    ∃ keys u tail, ops.keys h j = some (.normal keys,u) ∧
      es = .keys j (.normal keys)::tail ∧ Ordered i j (Copy.retaining excluded keys) tail := by
  have done := Copy.copies_iff.mpr ok
  change (Copy.copy i j excluded).run (Copy.operations ops) h = _ at done
  rw [Copy.copy] at done
  obtain ⟨keys,u,_,rfl,listed,rest⟩ := normal_step done
  exact ⟨keys,u,_,listed,rfl,traversal rest⟩

def descriptors : List Event → List Key
  | [] => []
  | .own _ k _::rest => k :: descriptors rest
  | _::rest => descriptors rest

def reads : List Event → List Key
  | [] => []
  | .read _ k _::rest => k :: reads rest
  | _::rest => reads rest

def shown : List Event → List Key
  | [] => []
  | .own _ k (.normal d)::rest =>
    if d.any Descriptor.enumerable then k :: shown rest else shown rest
  | _::rest => shown rest

def writes : List Event → List Key
  | [] => []
  | .write _ k _ _::rest => k :: writes rest
  | _::rest => writes rest

theorem Ordered.exact {ks} (order : Ordered i j ks es) :
    descriptors es = ks ∧ reads es = shown es ∧ writes es = reads es := by
  induction order with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | skip hidden _ ih =>
    obtain ⟨first,second,third⟩ := ih
    refine ⟨congrArg (_ :: ·) first,?_,third⟩
    rw [shown,hidden,ite_eq_right Bool.false_ne_true]
    exact second
  | copied visible _ ih =>
    obtain ⟨first,second,third⟩ := ih
    refine ⟨congrArg (_ :: ·) first,?_,congrArg (_ :: ·) third⟩
    rw [shown,visible,ite_eq_left rfl]
    exact congrArg (_ :: ·) second

theorem filtered {excluded}
    (ok : Copy.Copies ops h i (.object j) excluded ⟨.normal (),t,es⟩) :
    ∃ keys u, ops.keys h j = some (.normal keys,u) ∧
      descriptors es = Copy.retaining excluded keys ∧
      (∀ k, k ∈ descriptors es ↔ k ∈ keys ∧ k ∉ excluded) ∧
      reads es = shown es ∧ writes es = reads es := by
  obtain ⟨keys,u,_,listed,rfl,order⟩ := sequence ok
  obtain ⟨exactKeys,read,write⟩ := order.exact
  refine ⟨keys,u,listed,exactKeys,?_,read,write⟩
  intro k
  simp only [descriptors,exactKeys]
  exact Copy.retained_iff ..

end JsProof.Test262.LiteralCopy
