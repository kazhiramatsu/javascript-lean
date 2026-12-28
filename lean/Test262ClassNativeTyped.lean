import Test262ClassNativeExecutor

/-!
The pinned helper invokes a callback taking only its constructor
parameter. Validate every element kind, including Float16. A type tag
in the existing heritage machine is used only for the length-to-bytes
projection. The full element kind remains on each actual view.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

namespace Typed

def projection : Element → Heritage.Typed
  | .int8 => .int8
  | .uint8 => .uint8
  | .clamped => .clamped
  | .int16 => .int16
  | .uint16 | .float16 => .uint16
  | .int32 => .int32
  | .uint32 => .uint32
  | .float32 => .float32
  | .float64 => .float64
  | .bigInt64 => .bigInt64
  | .bigUint64 => .bigUint64

theorem width (e : Element) : (projection e).bytes = e.bytes := by cases e <;> rfl

def root (parameter : String) (e : Element) : Option World := do
  let (l,h) ← Classes.links Classes.empty none
  let cls : Installed := ⟨l.ctor,l.proto,[]⟩
  let heap := {h with extra := {h.extra with classes := [(parameter,cls)]}}
  return {baseName := parameter,base := .typed (projection e),root := cls,heap}

def block (e : Element) (n id : Nat) (w : World) : Fixed :=
  ⟨id,w.heap.nodes.length,e,n⟩

def build (w : World) (e : Element) (x : String) (arg : Arg) (expected : Nat) : Option Unit := do
  let (i,.typed tag n bytes,t) ← create w x arg | none
  let a := block e n i t
  guard (decide (tag = projection e ∧ bytes = a.size ∧ a.record.length = some expected))

def BuiltAs (w : World) (e : Element) (x : String) (arg : Arg) (expected : Nat) :=
  ∃ i t, Built w x arg i (.typed (projection e) expected (expected * e.bytes)) t ∧
    (block e expected i t).record.length = some expected ∧
    (block e expected i t).record.byteLength = expected * e.bytes

theorem length_checked {w e x arg expected} (ok : build w e x arg expected = some ()) :
    BuiltAs w e x arg expected := by
  obtain ⟨⟨i,kind,t⟩,made,seen⟩ := unpack ok
  cases kind <;> try cases seen
  rename_i tag n bytes
  obtain ⟨rfl,rfl,len⟩ := of_decide_eq_true (guarded seen)
  rw [Fixed.length] at len
  cases Option.some.inj len
  exact ⟨_,_,created made,Fixed.length _,by rw [TypedArrays.Witness.byteLength,Fixed.length];rfl⟩

def one (base : String) (e : Element) (c : TypedCase) : Option Unit := do
  let w ← root base e
  match c with
  | .length x n expected =>
    let t ← w.install ⟨x,base,false,.default⟩
    build t e x (.natural n) expected
  | .missing x y =>
    let t ← w.install ⟨x,base,false,.empty⟩
    let u ← failWith t x .reference
    let z ← u.install ⟨y,base,false,.superEmpty⟩
    build z e y .absent 0

def One (base : String) (e : Element) (c : TypedCase) :=
  ∃ w, root base e = some w ∧
    match c with
    | .length x n expected =>
      ∃ t, w.install ⟨x,base,false,.default⟩ = some t ∧ BuiltAs t e x (.natural n) expected
    | .missing x y =>
      ∃ t u z, w.install ⟨x,base,false,.empty⟩ = some t ∧
        Heritage.attempt t x .absent = some (.error (.thrown .reference),u) ∧
        u.install ⟨y,base,false,.superEmpty⟩ = some z ∧ BuiltAs z e y .absent 0

theorem one_sound {base e c} (ok : one base e c = some ()) : One base e c := by
  obtain ⟨_,started,more⟩ := unpack ok
  refine ⟨_,started,?_⟩
  cases c with
  | length =>
    obtain ⟨_,decl,ran⟩ := unpack more
    exact ⟨_,decl,length_checked ran⟩
  | missing =>
    obtain ⟨_,first,more⟩ := unpack more
    obtain ⟨_,thrown,more⟩ := unpack more
    obtain ⟨_,second,ran⟩ := unpack more
    exact ⟨_,_,_,first,failed thrown,second,length_checked ran⟩

def kinds : List Element :=
  [.int8,.uint8,.clamped,.int16,.uint16,.int32,.uint32,.float16,.float32,.float64,.bigInt64,.bigUint64]

theorem complete (e : Element) : e ∈ kinds := by cases e <;> simp [kinds]

def check (base : String) (c : TypedCase) : Option Unit :=
  guard (kinds.all fun e => (one base e c).isSome)

theorem every_kind {f : Element → Bool} {es : List Element} (all : es.all f = true)
    (e : Element) (member : e ∈ es) : f e = true := by
  induction es with
  | nil => cases member
  | cons a es ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
    cases member with
    | head => exact head
    | tail _ rest => exact ih tail rest

theorem every {base c} (ok : check base c = some ()) (e : Element) : One base e c := by
  have all := every_kind (guarded ok)
  have result := all e (complete e)
  cases ran : one base e c with
  | none => rw [ran] at result;cases result
  | some u => cases u;exact one_sound ran

end Typed
end JsProof.Test262.ClassNative
