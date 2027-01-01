import FlowProxyTrap
import ObjectTag

/-!
Object.prototype.toString and valueOf in the source realm. The array
brand follows proxy targets before an effectful @@toStringTag lookup.
A proxy around an error does not itself have [[ErrorData]].
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.ObjectMethods
open Objects.Tagging (builtin render surround)

def slots (m : Module) (h : Heap) (i : Nat) : Objects.Tagging.Slots :=
  {callable := Proxy.enabled m h i, errorData := (errorAt h i).isSome}

def display (m : Module) (i : Nat) : Action Val :=
  .read fun s =>
    Act.bind (Proxy.array s.heap i) fun array =>
      let tag := builtin array (slots m s.heap i)
      Act.bind (Act.readAt m i tagKey) fun supplied =>
        let result := render tag supplied
        if let .primitive (.text units) := result then
          if units.length ≤ 9007199254740991 then Act.pure result
          else .blocked "object string length"
        else .blocked "invalid object tag"

/-- The prototype chain of a boxed primitive is inaccessible to mutation
in this fragment. It contributes the standard Symbol and BigInt tags. -/
def stringify (m : Module) : Val → Action Val
  | .object i => display m i
  | .primitive .null => Act.pure (surround (ascii "Null"))
  | .primitive .undef => Act.pure (surround (ascii "Undefined"))
  | .primitive (.flag _) => Act.pure (surround (ascii "Boolean"))
  | .primitive (.number _) => Act.pure (surround (ascii "Number"))
  | .primitive (.text _) => Act.pure (surround (ascii "String"))
  | .primitive (.big _) => Act.pure (surround (ascii "BigInt"))
  | .symbol _ => Act.pure (surround (ascii "Symbol"))

def valueOf : Val → Action Val
  | .object i => Act.pure (.object i)
  | .primitive .undef | .primitive .null => Act.stop .typeError
  | _ => .blocked "object valueOf wrapper"

end JsProof.Flow.ObjectMethods
