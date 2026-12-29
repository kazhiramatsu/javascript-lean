import Test262BufferSurfaceProbe

/-!
Distinguish the live metadata of a getter from a deleted method name and arity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSurface
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (World key str num flag fn hidden objectProto functionProto)
open BufferBrand (proto callee initial field)
open JsProof.Test262.GeneratorMeta (Store V poisonCall unpack repack guarded writeCheck deleteCheck)

def names (h : Store) (id : ObjectId) (name : Text) (arity : Nat) (remove : Bool) :
    Option Store := do
  let b ← data h id (key "name") (.primitive (.text name)) false remove
  data b id (key "length") (num arity) false remove

def Names (h : Store) (id : ObjectId) (name : Text) (arity : Nat) (remove : Bool)
    (t : Store) : Prop :=
  ∃ b, Probed h id (key "name") (.primitive (.text name)) false remove b ∧
    Probed b id (key "length") (num arity) false remove t

theorem names_iff {id : ObjectId} : names h id name n erase = some t ↔ Names h id name n erase t := by
  constructor
  · intro ok
    rw [names] at ok
    obtain ⟨b,first,last⟩ := unpack ok
    exact ⟨b,data_iff.mp first,data_iff.mp last⟩
  · rintro ⟨b,first,last⟩
    rw [names]
    apply repack (data_iff.mpr first)
    exact data_iff.mpr last

/-- The getter is obtained from a fresh descriptor. Property helper
verification of the descriptor's own get field receives only a value.
The final target deletion operates on the prototype, leaving both
function metadata fields in place. -/
def accessor (name : Text) (n : Nat) : Option Store := do
  let (i,h) ← BufferMeta.descriptor (initial .getter .property) proto (key "immutable")
  let (.normal (.object f),a) ← Objects.get poisonCall h.heap i (key "get") (.object i) 1 | none
  guard (h.role f).callable
  let b ← names a f name n false
  let (.normal (.primitive .undef),c) ← Objects.get poisonCall b i (key "set") (.object i) 1 | none
  let o ← c.node proto
  let .accessor (some g) none false true ← o.own (key "immutable") | none
  guard (decide (g = f))
  deleteCheck c proto (key "immutable") true

structure AccessorProbe (name : Text) (n : Nat) (t : Store) : Prop where
  trace : ∃ i h f a b c o,
    BufferMeta.descriptor (initial .getter .property) proto (key "immutable") = some (i,h) ∧
    Get poisonCall h.heap i (key "get") (.object i) 1 (.normal (.object f),a) ∧
    (h.role f).callable = true ∧ Names a f name n false b ∧
    Get poisonCall b i (key "set") (.object i) 1 (.normal .undef,c) ∧ c.node proto = some o ∧
    o.own (key "immutable") = some (.accessor (some f) none false true) ∧
    deleteCheck c proto (key "immutable") true = some t

theorem accessor_iff : accessor name n = some t ↔ AccessorProbe name n t := by
  constructor
  · intro ok
    rw [accessor] at ok
    obtain ⟨⟨i,h⟩,desc,a⟩ := unpack ok
    obtain ⟨⟨r,s⟩,read,b⟩ := unpack a
    cases r with
    | typeError | throwValue => cases b
    | normal v =>
      cases v with
      | symbol | primitive => cases b
      | object f =>
        obtain ⟨_,callable,c⟩ := unpack b
        obtain ⟨seen,inspect,d⟩ := unpack c
        obtain ⟨⟨r,after⟩,getter,e⟩ := unpack d
        cases r with
        | typeError | throwValue => cases e
        | normal v =>
          cases v with
          | object | symbol => cases e
          | primitive v =>
            cases v <;> try cases e
            obtain ⟨o,node,q⟩ := unpack e
            obtain ⟨slot,prop,r⟩ := unpack q
            cases slot with
            | data => cases r
            | accessor g setter visible config =>
              cases g <;> cases setter <;> cases visible <;> cases config <;> try cases r
              obtain ⟨_,same,last⟩ := unpack r
              cases of_decide_eq_true (guarded same)
              exact ⟨i,h,_,s,seen,after,o,desc,get_iff.mpr read,guarded callable,names_iff.mp inspect,
                get_iff.mpr getter,node,prop,last⟩
  · rintro ⟨i,h,f,a,b,c,o,desc,getter,calls,marked,setter,node,prop,erase⟩
    rw [accessor]
    apply repack desc
    apply repack (get_iff.mp getter)
    apply repack (x := ()) _
    · apply repack (names_iff.mpr marked)
      apply repack (get_iff.mp setter)
      apply repack node
      apply repack prop
      apply repack (x := ()) _
      · exact erase
      · rw [decide_eq_true rfl]; rfl
    · rw [calls]; rfl

def callable (m : Method) (name : Text) (n : Nat) : Option Store := do
  let h := initial m .property
  let (.normal (.object f),a) ← Objects.get poisonCall h.heap proto (key m.name) (.object proto) 1 | none
  guard (h.role f).callable
  let b ← data a proto (key m.name) (.object f) true true
  names b f name n true

structure CallableProbe (m : Method) (name : Text) (n : Nat) (t : Store) : Prop where
  trace : ∃ f a b,
    Get poisonCall (initial m .property).heap proto (key m.name) (.object proto) 1
      (.normal (.object f),a) ∧
    ((initial m .property).role f).callable = true ∧
    Probed a proto (key m.name) (.object f) true true b ∧ Names b f name n true t

theorem callable_iff : callable m name n = some t ↔ CallableProbe m name n t := by
  constructor
  · intro ok
    rw [callable] at ok
    dsimp only at ok
    obtain ⟨⟨r,a⟩,read,b⟩ := unpack ok
    cases r with
    | typeError | throwValue => cases b
    | normal v =>
      cases v with
      | symbol | primitive => cases b
      | object f =>
        obtain ⟨_,yes,c⟩ := unpack b
        obtain ⟨b,trial,d⟩ := unpack c
        exact ⟨f,a,b,get_iff.mpr read,guarded yes,data_iff.mp trial,names_iff.mp d⟩
  · rintro ⟨f,a,b,read,yes,probe,marked⟩
    rw [callable]
    apply repack (get_iff.mp read)
    apply repack (x := ()) _
    · apply repack (data_iff.mpr probe)
      exact names_iff.mpr marked
    · rw [yes]; rfl

end JsProof.Test262.BufferSurface
