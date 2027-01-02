import JModelArrayChanges

/-!
Invert successful slice or splice for any array-like object. The
measured length and both conversions determine the allocation count,
then this exact allocation supplies the heap for every property edit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ArrayActions
open Objects.ArrayEdit (Ops Plan Method measure remaining)
open Objects.ArraySearch (toLength limit)
open Objects (Heap)
variable {S : Type} {ops : Ops S} {input post : Heap S} {i j n : Nat}
  {args : List Objects.Value} {m : Method} {p : Plan}

def cut (m : Method) (i : Nat) (args : List Objects.Value) : Objects.ArrayUpdate.Request :=
  ⟨.cut m,.object i,args⟩

def Capture (ops : Ops S) (input : Heap S) (m : Method) (i : Nat) (args : List Objects.Value)
    (p : Plan) (post : Heap S) :=
  let r : Objects.ArrayEdit.Request := ⟨m,.object i,args⟩
  ∃ len first second measured converted ready,
    measure ops input i = some (.normal len,measured) ∧
    ops.base.convert measured r.start = some (.normal first,converted) ∧
    remaining ops converted r = some (.normal second,ready) ∧
    ops.allocate ready i p.count = some (.normal p.target,post) ∧
    p = r.plan i p.target (toLength len) first second ∧ p.finalLength ≤ limit

theorem capture_iff : Capture ops input m i args p post ↔
    UpdateTrace.Prepared ops input (cut m i args) (.normal (.cut p)) post := by
  rw [UpdateTrace.prepared_iff,cut,Objects.ArrayUpdate.cut_setup]
  constructor
  · rintro ⟨len,x,y,u,v,w,read,one,two,made,plan,size⟩
    rw [Objects.ArrayEdit.captured (t := input) (i := i) rfl read one two]
    generalize target : p.target = j at plan
    subst p
    exact Objects.ArrayEdit.allocated size made
  · intro ready
    obtain ⟨_,_,len,x,y,_,u,v,w,box,measure,first,second,made,rfl,size⟩ :=
      Objects.ArrayEdit.prepared ready
    cases box
    exact ⟨len,x,y,u,v,w,measure,first,second,made,rfl,size⟩

theorem cut_plan {q} (ready : UpdateTrace.Prepared ops input (cut m i args) (.normal q) post) :
    ∃ p, q = .cut p ∧ Capture ops input m i args p post := by
  have prep := UpdateTrace.prepared_iff.mp ready
  rw [cut,Objects.ArrayUpdate.prepare] at prep
  obtain ⟨⟨status,_⟩,_,eq⟩ := Objects.Assign.map_some prep
  cases status with
  | normal p => cases eq; exact ⟨p,rfl,capture_iff.mpr ready⟩
  | _ => cases eq

theorem splice_iff :
    Normal ops input (cut m i args) n (.object j) post ↔
      ∃ p u, Capture ops input m i args p u ∧ p.target = j ∧
        Series.Path (Change ops) u p.script post ∧ p.script.length = n := by
  constructor
  · rintro ⟨q,u,ready,answer,run,size⟩
    obtain ⟨p,rfl,start⟩ := cut_plan ready
    exact ⟨p,u,start,(Objects.Value.object.inj answer).symm,run,size⟩
  · rintro ⟨p,u,start,rfl,run,size⟩
    exact ⟨.cut p,u,capture_iff.mp start,rfl,run,size⟩

end JsProof.JSCert.Registered.ArrayActions
