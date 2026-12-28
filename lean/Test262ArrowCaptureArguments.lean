import Test262ArrowCaptureScope
import Test262GeneratorMetaEval

/-!
The ordinary outer function creates its own arguments object. The arrow has
no implicit one. Each invocation preserves object identity in the alias branch.
In the sloppy formal named arguments, the inner binding shadows the outer one,
even if the named parameter's value is undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowCapture
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open GeneratorMeta (fn flag hidden)
open Objects.ArrayCallback (bindThis)

namespace Arguments
open CallArguments.BindingScope (install)
open CallArguments (bag)

def owner (strict : Bool) (actual : List V) : Context :=
  let a := install strict {} actual []
  .function ⟨if strict then .undef else .object 5,none⟩ a.frame.localNames

def closure (strict : Bool) (actual : List V) (shadow : Bool) : Closure :=
  ⟨owner strict actual,if shadow then "arguments" else "_",.arguments⟩

theorem activation (strict : Bool) (actual : List V) :
    (install strict {} actual []).arguments = some (CallArguments.make strict actual) ∧
    (CallArguments.make strict actual).node 1 = some (bag strict actual) ∧
    (bag strict actual).own Objects.Assign.lengthKey = some (Objects.Arguments.size actual.length) ∧
    (owner strict actual).lookup "arguments" = some (.object 1) := by
  cases strict <;> exact ⟨rfl,rfl,CallArguments.count_own _ _,rfl⟩

/-- The activation's own scope extends the arguments model with a global
object, the actual Function prototype and the locally allocated arrow.
The object identities here are private to the enclosing invocation. -/
def create (strict : Bool) (actual : List V) (shadow : Bool) :=
  let h := CallArguments.make strict actual
  let t := (h.allocate {prototype := some 0}).2
  let (proto,u) := t.allocate FunctionNew.functionParent
  let (i,z) := u.allocate (fn proto (if shadow then "" else "af") 1)
  (i,closure strict actual shadow,z)

theorem endpoints (strict actual shadow) :
    let (i,fnObject,h) := create strict actual shadow
    i = 7 ∧ fnObject = closure strict actual shadow ∧
    h.node 1 = some (bag strict actual) ∧
    h.node i = some (fn 6 (if shadow then "" else "af") 1) := ⟨rfl,rfl,rfl,rfl⟩

def same (strict : Bool) (actual : List V) : Option Bool := do
  let args ← (owner strict actual).lookup "arguments"
  let (_,arrow,_) := create strict actual false
  let observed ← arrow.invoke .undef []
  pure (GeneratorMeta.strict args observed)

theorem identical (strict actual receiver inner) :
    (closure strict actual false).invoke receiver inner = some (.object 1) := by
  exact (inherit_arguments (owner strict actual) receiver inner).trans
    (activation strict actual).2.2.2

theorem same_true (strict actual) : same strict actual = some true :=
  repack (activation strict actual).2.2.2 (repack (identical strict actual .undef []) rfl)

def shadow (outside inside : Nat) :=
  let (_,arrow,_) := create false [num outside] true
  arrow.invoke .undef [num inside]

theorem escapes (outside inside : Nat) :
    shadow outside inside = some (num inside) :=
  bind_arguments (owner false [num outside]) .undef _ []

theorem formal_before_capture (strict actual this v vs) :
    (closure strict actual true).invoke this (v::vs) = some v := bind_arguments _ _ _ _
end Arguments

end JsProof.Test262.ArrowCapture
