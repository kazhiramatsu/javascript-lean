import Test262ReferencePrimitiveRun
import ObjectRules

/-!
Every read runs ordinary Set followed by retrieval at a fresh wrapper. Every accepted write projects both the original receiver and the post-trap heap. With a true set result, both strict and sloppy PutValue succeed, including the effective mode of indirect eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferencePrimitive
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor ObjectId Outcome Key)
open Objects
open Values (Number Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexProperty (allowed permit)
open Compound.ArithmeticNumber (sum)

variable {remote writing : Bool} {f : Family} {h s t : Heap}

def Fetched (remote : Bool) (f : Family) (assigned expected : Text) (h t : Heap) :=
  let i := proto remote f
  let v := Family.base false remote f
  ∃ u a, Objects.Set inert h i targetKey (.primitive (.text assigned))
    (.object i) 2 (.normal true,u) ∧ value remote u v = some (v,a) ∧
    Invocation.Retrieved (ops remote) a v targetKey (.normal (.primitive (.text expected)),t)

theorem read_iff :
    read remote f a b h = some t ↔ Fetched remote f a b h t := by
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,first,rest⟩ := unpack ok
    cases result with
    | normal value =>
      cases value with
      | false => cases rest
      | true =>
        obtain ⟨⟨x,w⟩,seen,rest⟩ := unpack rest
        obtain ⟨_,eq,rest⟩ := unpack rest
        have hit := allowed eq
        subst x
        obtain ⟨⟨out,t⟩,got,rest⟩ := unpack rest
        cases out with
        | normal v =>
          obtain ⟨_,yes,rest⟩ := unpack rest
          cases rest
          have same := allowed yes
          subst v
          exact ⟨u,w,Objects.set_iff.mpr first,seen,Invocation.getV_iff.mp got⟩
        | _ => cases rest
    | _ => cases rest
  · rintro ⟨_,_,set,seen,get⟩
    exact repack (Objects.set_iff.mp set) (repack seen (repack (permit rfl)
      (repack (Invocation.getV_iff.mpr get) (repack (permit rfl) rfl))))

theorem Fetched.wrapper (path : Fetched remote f a b h t) :
    let v := Family.base false remote f
    ∃ u s id o box,
      value remote u v = some (v,s) ∧
      Lineage.coerce (realm remote) s v = some (.normal id,box) ∧
      Boxing.New s o id box ∧ o.prototype = some (proto remote f) ∧
      Objects.Get inert box id targetKey v box.nodes.length (.normal (.primitive (.text b)),t) := by
  obtain ⟨u,s,_,seen,got⟩ := path
  obtain ⟨id,o,box,wrapped,made,parent,_⟩ := fresh false remote f s
  obtain ⟨i,w,actual,read⟩ := receiver _ (Invocation.getV_iff.mpr got)
  have eq := Option.some.inj (actual.symm.trans wrapped)
  cases eq
  exact ⟨u,s,_,o,_,seen,wrapped,made,parent,Objects.get_iff.mpr read⟩

def Assigned (remote : Bool) (f : Family) (n : Nat) (h t : Heap) :=
  ∃ s, install remote f h = some s ∧
    PrimitivePut.Stored (realm remote) hooks inert s (Family.base true remote f)
      targetKey rhs 3 (.normal true,t) ∧
    t.extra.events = observed remote f h :: h.extra.events ∧ count t f = some (num n)

theorem assign_iff :
    assign remote f n h = some t ↔ Assigned remote f n h t := by
  constructor
  · intro ok
    obtain ⟨s,setup,rest⟩ := unpack ok
    obtain ⟨⟨result,u⟩,ran,rest⟩ := unpack rest
    cases result with
    | normal v =>
      cases v with
      | false => cases rest
      | true =>
        obtain ⟨_,events,rest⟩ := unpack rest
        obtain ⟨x,value,rest⟩ := unpack rest
        obtain ⟨_,yes,rest⟩ := unpack rest
        cases rest
        have same := allowed yes
        subst x
        exact ⟨s,setup,PrimitivePut.store_iff.mp ran,allowed events,value⟩
    | _ => cases rest
  · rintro ⟨s,setup,ran,events,value⟩
    exact repack setup (repack (PrimitivePut.store_iff.mpr ran) (repack (permit events)
      (repack value (repack (permit rfl) rfl))))

theorem Assigned.effective (path : Assigned remote f n h t) (strict : Bool) :
    let v := Family.base true remote f
    ∃ s id o box, install remote f h = some s ∧
      Lineage.coerce (realm remote) s v = some (.normal id,box) ∧
      Boxing.New s o id box ∧ o.prototype = some (proto remote f) ∧
      PrimitivePut.Walk hooks inert box targetKey rhs v 3 id (.normal true,t) ∧
      PrimitivePut.put (referenceStrict strict remote) (realm remote) hooks inert s v targetKey rhs 3 =
        some (.normal (),t) ∧
      t.extra.events = observed remote f h :: h.extra.events ∧ count t f = some (num n) := by
  obtain ⟨s,setup,path,events,value⟩ := path
  obtain ⟨id,o,box,wrapped,made,parent,_⟩ := fresh true remote f s
  refine ⟨s,id,o,box,setup,wrapped,made,parent,?_,path.accepted _,events,value⟩
  cases path.2 with
  | normal actual walk =>
    cases Option.some.inj (actual.symm.trans wrapped)
    exact walk

end JsProof.Test262.ReferencePrimitive
