import Test262ModuleDynamicLoad
import ObjectExoticPrimitive
import ObjectEnumerateProxy
import ObjectEnumerateResult

/-!
Argument values and heap for EvaluateImportCall. Id 5 identifies the same thrown Test262Error across ToString, Get("with") and entry enumeration. Only data and the indicated throwing methods are reachable. The getter event records the checked receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption
open Values

inductive Specifier where
  | text (units : Text)
  | throwing
  deriving Repr

inductive Literal where
  | scalar (value : Datum)
  | symbol (description : Text)
  | object
  deriving Repr

inductive Trap where
  | abrupt | filtered | json
  deriving Repr, DecidableEq

inductive Options where
  | omitted
  | raw (v : Literal)
  | plain
  | field (v : Literal)
  | entry (key : Text) (v : Literal)
  | withGetter
  | entryGetter (key : Text)
  | proxy (handler : Trap)
  deriving Repr

structure Call where
  specifier : Specifier
  options : Options
  deriving Repr

inductive Event where
  | toString | withGetter | valueGetter | keys
  | descriptor (k : Objects.Key)
  | read (k : Objects.Key)
  deriving Repr, DecidableEq

abbrev Log := List Event
abbrev Heap := Objects.Heap Log

def ascii (s : String) : Text := (bytes s).map Char.toNat
def withKey := Objects.Key.string (ascii "with")
def typeKey := Objects.Key.string (ascii "type")
def hiddenKey := Objects.Key.string (ascii "nonEnumerable")
def absentKey := Objects.Key.string (ascii "absent")
def json := Objects.Value.primitive (.text (ascii "json"))

def thrown := Objects.Value.object 5

def Literal.eval : Literal → Objects.Value
  | .scalar d => .primitive d
  | .symbol _ => .symbol 0
  | .object => .object 8

def Specifier.eval : Specifier → Objects.Value
  | .text t => .primitive (.text t)
  | .throwing => .object 6

def Options.eval : Options → Objects.Value
  | .omitted => .primitive .undef
  | .raw v => v.eval
  | _ => .object 0

def Options.outer : Options → Objects.Object
  | .withGetter => { properties := [(withKey,.accessor (some 4) none true true)] }
  | .field v => { properties := [(withKey,.fresh v.eval)] }
  | .entry .. | .entryGetter .. | .proxy .. => { properties := [(withKey,.fresh (.object 1))] }
  | _ => {}

def Options.inner : Options → Objects.Object
  | .entry k v => {properties := [(.string k,.fresh v.eval)]}
  | .entryGetter k => {properties := [(.string k,.accessor (some 4) none true true)]}
  | _ => {}

def realm (o : Options) : Heap :=
  ⟨[o.outer,o.inner,{},{},{},{},
    {properties := [(Objects.Conversion.toStringKey,.fresh (.object 7))]},{},{},{},{},{},{}],[]⟩

def note (h : Heap) (event : Event) : Heap := {h with extra := h.extra ++ [event]}

def getter : Objects.Calls Log
  | 4,.object 0,[],h => (.throwValue thrown,note h .withGetter)
  | 4,.object 1,[],h => (.throwValue thrown,note h .valueGetter)
  | _,_,_,h => (.typeError,h)

def read (h : Heap) (i : Nat) (k : Objects.Key) :=
  Objects.get getter h i k (.object i) 2

def methods : Objects.Conversion.Operations Log where
  get := read
  callable _ v := decide (v = .object 7)
  call h m this args := do
    guard (m = .object 7 ∧ this = .object 6 ∧ args = [])
    return (.throwValue thrown,note h .toString)

def convert (c : Call) :=
  Objects.Conversion.Exotic.run methods 1 (realm c.options) (some .string) c.specifier.eval

theorem captured (o : Options) :
    Objects.Conversion.Exotic.Converts methods 1 (realm o) (some .string) (.object 6)
      (.throwValue thrown,note (realm o) .toString) := by
  exact Objects.Conversion.Exotic.run_iff.mp rfl

theorem getter_identity :
    Objects.Get getter (realm .withGetter) 0 withKey (.object 0) 2
      (.throwValue thrown,note (realm .withGetter) .withGetter) := Objects.get_iff.mpr rfl

theorem entry_identity (k : Text) :
    Objects.Get getter (realm (.entryGetter k)) 1 (.string k) (.object 1) 2
      (.throwValue thrown,note (realm (.entryGetter k)) .valueGetter) := by
  let h := realm (.entryGetter k)
  have hit : (Options.entryGetter k).inner.own (.string k) =
      some (.accessor (some 4) none true true) := by
    change (if Objects.Key.string k = .string k then some _ else none) = _
    rw [ite_eq_left rfl]
  exact ⟨_,.own (o := (Options.entryGetter k).inner) rfl hit,.getter⟩

end JsProof.Test262.DynamicOption
