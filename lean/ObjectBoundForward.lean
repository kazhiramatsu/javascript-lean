import ObjectRules

/-! ECMA-262 (2025) §10.4.1.1. Bound function [[Call]] forwards a
fixed receiver, with earlier arguments prepended. Only this internal
method is modelled here. Creation, name, length, callable checks and
[[Construct]] belong to the embedding. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BoundForward

structure Binding where
  target : ObjectId
  receiver : Value
  args : List Value

variable {S : Type}
abbrev Call (S : Type) := Heap S → ObjectId → Value → List Value → Option (Outcome S Value)

def Binding.invoke (b : Binding) (call : Call S) (h : Heap S) (_this : Value)
    (vs : List Value) := call h b.target b.receiver (b.args ++ vs)

theorem forwarded {b : Binding} {call : Call S} :
    b.invoke call h self args = some result ↔
      call h b.target b.receiver (b.args ++ args) = some result := Iff.rfl

theorem ignores (b : Binding) (call : Call S) (h : Heap S) (left right : Value) (args : List Value) :
    b.invoke call h left args = b.invoke call h right args := rfl

theorem compose (inner outer : Binding) (call : Call S)
    (h : Heap S) (self : Value) (args : List Value) :
    outer.invoke (fun t _ v xs => inner.invoke call t v xs) h self args =
      ({inner with args := inner.args ++ outer.args} : Binding).invoke call h self args := by
  dsimp only [Binding.invoke]
  rw [List.append_assoc]

end JsProof.Objects.BoundForward
