import JModelImmutableSurfaceProbe

/-!
The accessor descriptor and the method use different reference paths.
Only the latter deletes the function's metadata. The actual descriptor
object is used for both accessor reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableSurfaceMethod
open Test262 Objects Objects.Buffers Objects.Buffers.Lock
open Test262.BufferSurface
open BufferBrand (proto callee initial)
open GeneratorMeta (Store V key num poisonCall writeCheck deleteCheck)
open AsyncMachine (Ends)
open ImmutableMachine (ask put query update action)
open Flow.Linear (Code)
open ImmutableSurfaceProbe

variable {t : Store} {m : Method} {n : Nat} {name : Values.Text}

def Accessor (name : Values.Text) (n : Nat) (t : Store) :=
  ∃ i h f a b c obj,
    Ends (.action (fun g => BufferMeta.descriptor g proto (key "immutable")) "descriptor")
      (initial .getter .property) i h ∧
    Ends (read i (key "get") 1) h.heap (.normal (.object f)) a ∧
    (h.role f).callable = true ∧ Metadata a f name n false b ∧
    Ends (read i (key "set") 1) b (.normal .undef) c ∧
    Ends (ask fun g => g.node proto) c obj c ∧
    obj.own (key "immutable") = some (.accessor (some f) none false true) ∧
    Ends (finish proto (key "immutable") true) c () t

theorem accessor_iff : Accessor name n t ↔ AccessorProbe name n t := by
  constructor
  · rintro ⟨i,h,f,a,b,c,obj,desc,first,role,fields,second,node,own,erase⟩
    exact ⟨i,h,f,a,b,c,obj,action.mp desc,read_iff.mp first,role,metadata_iff.mp fields,
      read_iff.mp second,(query.mp node).1,own,update.mp erase⟩
  · rintro ⟨i,h,f,a,b,c,obj,desc,first,role,fields,second,node,own,erase⟩
    exact ⟨i,h,f,a,b,c,obj,action.mpr desc,read_iff.mpr first,role,metadata_iff.mpr fields,
      read_iff.mpr second,query.mpr ⟨node,rfl⟩,own,update.mpr erase⟩

def Callable (m : Method) (name : Values.Text) (n : Nat) (t : Store) :=
  ∃ f a b,
    Ends (read proto (key m.name) 1) (initial m .property).heap (.normal (.object f)) a ∧
    ((initial m .property).role f).callable = true ∧
    Probe a proto (key m.name) (.object f) true true b ∧ Metadata b f name n true t

theorem method_iff : Callable m name n t ↔ CallableProbe m name n t := by
  constructor
  · rintro ⟨f,a,b,get,role,check,fields⟩
    exact ⟨f,a,b,read_iff.mp get,role,probe_iff.mp check,metadata_iff.mp fields⟩
  · rintro ⟨f,a,b,get,role,check,fields⟩
    exact ⟨f,a,b,read_iff.mpr get,role,probe_iff.mpr check,metadata_iff.mpr fields⟩

theorem removed (run : Callable m name n t) :
    ∃ f a b, Ends (read proto (key m.name) 1) (initial m .property).heap
        (.normal (.object f)) a ∧
      (¬ Properties.Enumerates a proto (key m.name)) ∧
      (∃ o, b.node proto = some o ∧ o.own (key m.name) = none) ∧
      Metadata b f name n true t := by
  obtain ⟨f,a,b,get,_,probe,fields⟩ := run
  exact ⟨f,a,b,get,(deletes probe).1,(deletes probe).2,fields⟩

end JsProof.JSCert.Registered.ImmutableSurfaceMethod
