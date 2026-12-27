import ObjectCompoundBinary
import ObjectStringConversion
import ObjectAssign

/-! The + branch with a string on the left. Both primitive conversions
use the default hint and precede ToString. The numeric branch is
unavailable. Primitive conversion effects remain in the returned heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Plus
open Compound
open Values (Text)

def join (codec : Codec) : Binary → Value → Value → Option (Completion Value)
  | .add,.primitive (.text s),v => do
    let .normal t ← codec.asText v | none
    guard (allowed (s ++ t))
    return .normal (.primitive (.text (s ++ t)))
  | _,_,_ => none

variable {S : Type}

def arithmetic (ops : Ops S) : Arithmetic S :=
  ⟨ops.conversion,ops.toPrimitive,fun _ => none,join ops.codec⟩

def add (ops : Ops S) (h : Heap S) (s : Text) (right : Value) : Option (Text × Heap S) := do
  let (.normal (.primitive (.text u)),t) ←
    calculate (arithmetic ops) .add h (.primitive (.text s)) right | none
  return (u,t)

def Adds (ops : Ops S) (h : Heap S) (s : Text) (v : Value) (u : Text) (t : Heap S) :=
  Calculated (arithmetic ops) .add h (.primitive (.text s)) v
    (.normal (.primitive (.text u)),t)

variable {ops : Ops S} {h t : Heap S}

theorem add_iff : add ops h s v = some (u,t) ↔ Adds ops h s v u t := by
  constructor
  · intro ok
    obtain ⟨r,run,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next => cases rest;exact calculate_iff.mp run
    next => cases rest
  · intro ok
    rw [add,calculate_iff.mpr ok]
    rfl

theorem joined {codec : Codec} (ok : join codec .add (.primitive (.text s)) v =
    some (.normal (.primitive (.text u)))) :
    ∃ right, codec.asText v = some (.normal right) ∧
      u = s ++ right ∧ Text.Representable u := by
  unfold join at ok
  obtain ⟨c,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases rest
  | normal r =>
    dsimp only at rest
    cases valid : allowed (s ++ r) <;> rw [valid] at rest <;> cases rest
    exact ⟨r,read,rfl,allowed_iff.mp valid⟩

theorem normal (ok : Adds ops h s v u t) :
    ∃ prim right,
      Conversion.Exotic.Converts ops.conversion ops.toPrimitive h none v (.normal prim,t) ∧
      ops.codec.asText prim = some (.normal right) ∧
      u = s ++ right ∧ Text.Representable u := by
  cases ok with
  | done left rhs result =>
    have exactLeft := convert_iff.mpr left
    cases exactLeft
    cases rhs with
    | normal cv step =>
      cases step
      obtain ⟨r,converted,finish⟩ := joined result
      exact ⟨_,r,cv,converted,finish⟩

end JsProof.Objects.Strings.Plus
