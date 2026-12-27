import Test262StringMember

/-! Closures that use their dynamic this. Reading this.value is delayed
until the coercion invokes the closure. Only primitive data values can
be appended to the empty string. The alternative closure creates a
fresh Number wrapper on each invocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringFactory
open Objects
open Values (Datum Text)
open StringScripts (World State getter proto codec)
open PrimitiveHome (key)

inductive Closure where
  | valueText
  | numberObject
  deriving Lean.ToExpr

def valueKey := key "value"

def invoke (h : World) (this : Objects.Value) : Closure →
    Option (Outcome State Objects.Value)
  | .valueText => do
    let .object i := this | none
    let (.normal (.primitive d),t) ← StringScripts.lookup h i valueKey | none
    let s ← codec.render d
    if Strings.allowed s then return (.normal (.primitive (.text s)),t) else none
  | .numberObject => do
    let (v,t) ← StringScripts.simple (.boxed (.datum (.number .posZero))) h
    return (.normal v,t)

theorem value_text_iff :
    invoke h this .valueText = some out ↔
    ∃ i d s t, this = .object i ∧
      Get getter h i valueKey this 3 (.normal (.primitive d),t) ∧
      codec.render d = some s ∧ Text.Representable s ∧
      out = (.normal (.primitive (.text (s ++ []))),t) := by
  constructor
  · intro ok
    cases this with
    | object i =>
      obtain ⟨r,read,rest⟩ := Assign.bind_some_iff.mp ok
      split at rest
      next d t =>
        obtain ⟨s,text,finish⟩ := Assign.bind_some_iff.mp rest
        split at finish
        next yes =>
          cases finish
          exact ⟨i,d,s,t,rfl,StringScripts.lookup_iff.mp read,text,
            Strings.allowed_iff.mp yes,by rw [List.append_nil]⟩
        next => cases finish
      next => cases rest
    | _ => cases ok
  · rintro ⟨i,d,s,t,rfl,read,text,valid,rfl⟩
    rw [List.append_nil]
    exact Assign.bind_some_iff.mpr ⟨_,StringScripts.lookup_iff.mpr read,
      Assign.bind_some_iff.mpr ⟨s,text,by rw [ite_eq_left (Strings.allowed_iff.mpr valid)];rfl⟩⟩

def boxed (h : World) : World :=
  let (i,t) := h.allocate (proto 10)
  {t with extra.wrappers := (i,.primitive (.number .posZero)) :: h.extra.wrappers}

theorem fresh_number (h : World) (this : Objects.Value) :
    invoke h this .numberObject = some (.normal (.object h.nodes.length),boxed h) ∧
    h.node h.nodes.length = none ∧ (boxed h).node h.nodes.length = some (proto 10) ∧
    (boxed h).extra.wrappers =
      (h.nodes.length,.primitive (.number .posZero)) :: h.extra.wrappers :=
  ⟨rfl,h.allocate_fresh (proto 10),h.node_allocate (proto 10),rfl⟩

structure Frame where
  scope : StringCoercion.Frame
  closures : List (ObjectId × Closure) := []

def Frame.find (f : Frame) : Objects.Value → Option Closure
  | .object i => (f.closures.find? fun a => a.1 == i).map Prod.snd
  | _ => none

def Frame.ops (f : Frame) : Strings.Ops State :=
  let base := StringSplitOrder.ops f.scope.methods
  {base with
    conversion.callable := fun h fn => (f.find fn).isSome || base.conversion.callable h fn
    conversion.call := fun h fn this args =>
      match f.find fn with
      | none => base.conversion.call h fn this args
      | some c => invoke h this c}

theorem called {f : Frame} (hit : f.find fn = some c) (h : World) (this : Objects.Value)
    (args : List Objects.Value) :
    f.ops.conversion.callable h fn = true ∧
      f.ops.conversion.call h fn this args = invoke h this c := by
  simp only [Frame.ops,hit,Option.isSome_some,Bool.true_or,and_self]

theorem forwarded {f : Frame} (hit : f.find fn = none) (h : World) (this : Objects.Value)
    (args : List Objects.Value) :
    f.ops.conversion.call h fn this args = StringSplitOrder.call f.scope.methods h fn this args := by
  simp only [Frame.ops,hit]
  rfl

end JsProof.Test262.StringFactory
