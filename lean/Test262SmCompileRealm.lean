import Test262HarnessSelfAtom
import ObjectDefineProperty
import ObjectReflectConstruct
import ObjectBoundProperties

/-!
Projected tables for the dynamic constructors. The bound function is constructible, has no own prototype initially and receives a non-enumerable non-configurable getter. The single-element argument array has an own data element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCompile
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open Objects.Reflection
open FunctionDispatch.Effects (Collected collected_iff)

inductive Kind where
  | ordinary | generator | asyncFunction | asyncGenerator
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.binding : Kind → String
  | .ordinary => "Function"
  | .generator => "Generator"
  | .asyncFunction => "AsyncFunction"
  | .asyncGenerator => "AsyncGenerator"

def Kind.capability : Kind → ClassDefinition.Callable
  | .ordinary => .ordinary
  | .generator => .nonConstructor .generator
  | .asyncFunction => .nonConstructor .asyncFn
  | .asyncGenerator => .nonConstructor .asyncGenerator

def Kind.intrinsic : Kind → String
  | .ordinary => "Function"
  | .generator => "GeneratorFunction"
  | .asyncFunction => "AsyncFunction"
  | .asyncGenerator => "AsyncGeneratorFunction"

abbrev original := 35
abbrev bound := 36
abbrev getter := 37
abbrev attributes := 38
abbrev base := 39
abbrev ctor := 40
abbrev witness := 41
abbrev args := 42
abbrev arrayProto := 43

def wrapper := BoundProperties.make (some 27) 0 0 []
def installed := wrapper.put (key "prototype") (.accessor (some getter) none false false)
def inherited (f : Kind) : Object :=
  {prototype := some 27,properties :=
    [(key "constructor",.data (.object ctor) (decide (f = .ordinary)) false true)]}

def bodyValue (s : Text) : V := .primitive (.text s)

def frame (f : Kind) (s : Text) (b : Object) (nt c : V) : World :=
  let fn : Object := {prototype := some 27}
  let h := HarnessSelf.initial
  let g := (h.node 1).getD {}
  let captured := if f = .ordinary then
      (key "Function",Descriptor.data (.object ctor) true false true)
    else TryCatch.global f.binding c
  let g := {g with properties := TryCatch.global "getProtoCalled" (flag false)::
    TryCatch.global "newTarget" nt::captured::g.properties}
  let h := h.setNode 1 g
  {h with nodes := h.nodes ++ [fn,b,fn,
    {prototype := some 0,properties := [TryCatch.field "get" (.object getter)]},
    inherited f,{prototype := some (if f = .ordinary then 27 else 44),properties := [(key "name",.data (str f.intrinsic) false false true)]},
    {prototype := some base},Arrays.build (some arrayProto) 1 [some (bodyValue s)],Arrays.build (some 0) 0 [],fn]}

def raw (f s) := frame f s wrapper .undef .undef
def defined (f s) := frame f s installed .undef .undef

def mark (h : World) := (write false "getProtoCalled" (flag true) h).getD h

def hooks : JsProof.Objects.Properties.Hooks TryCatch.State :=
  {call := fun id self xs h =>
    if id == getter && decide (self = .object bound) && xs.isEmpty then
      (.normal (.primitive .null),mark h)
    else (.typeError,h)
   callable := fun _ id => id == getter}

theorem setup (f s) :
    wrapper.own (key "prototype") = none ∧
    ClassDefinition.Constructible (.bound .ordinary) ∧
    JsProof.Objects.Properties.defineProperty .object hooks (raw f s) 2 (.object bound)
       (key "prototype") (.object attributes) = some (.normal (.object bound),defined f s) ∧
    installed.own (key "prototype") = some (.accessor (some getter) none false false) :=
  ⟨BoundProperties.no_prototype_property _ _ _ _,.bound .ordinary,rfl,rfl⟩

def named (f s) := frame f s installed (.object bound) .undef
def ready (f s) := frame f s installed (.object bound) (.object ctor)

theorem resolves (f : Kind) (s) (strict : Bool) :
    write strict "newTarget" (.object bound) (defined f s) = some (named f s) ∧
    (f ≠ .ordinary →
      Get hooks.call (named f s) witness (key "constructor") (.object witness) 2
        (.normal (.object ctor),named f s) ∧
      write strict f.binding (.object ctor) (named f s) = some (ready f s)) ∧
    fetch strict f.binding (ready f s) = some (.object ctor) ∧
    fetch strict "newTarget" (ready f s) = some (.object bound) ∧
    fetch strict "getProtoCalled" (ready f s) = some (flag false) := by
  cases f <;> cases strict <;> refine ⟨rfl,?_,rfl,rfl,rfl⟩ <;>
    first | exact fun no => False.elim (no rfl)
          | exact fun _ => ⟨get_iff.mpr rfl,rfl⟩

def enabled (_ : World) (i : ObjectId) :=
  i == ctor || (i == bound && (ClassDefinition.Callable.bound .ordinary).constructor)

def ops : ArraySearch.Ops TryCatch.State :=
  ArraySearch.ordinary hooks.call (fun _ _ => none) fun h v =>
    match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

theorem list (f s) :
    Construct.select enabled (ready f s) (.object ctor) (some (.object bound)) =
      some (ctor,bound) ∧
    Collected ops (ready f s) args 1 [bodyValue s] (ready f s) := by
  refine ⟨rfl,collected_iff.mp ?_⟩
  cases f <;> rfl

theorem getter_effect (f s) (strict : Bool) :
    Get hooks.call (ready f s) bound (key "prototype") (.object bound) 1
      (.normal (.primitive .null),mark (ready f s)) ∧
    write strict "getProtoCalled" (flag true) (ready f s) = some (mark (ready f s)) ∧
    fetch strict "getProtoCalled" (mark (ready f s)) = some (flag true) := by
  cases f <;> cases strict <;> exact ⟨get_iff.mpr rfl,rfl,rfl⟩

end JsProof.Test262.SmCompile
