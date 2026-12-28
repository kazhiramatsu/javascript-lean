import ObjectStringHintKey
import ObjectToDescriptor
import ObjectOutcomeTrace

/-! ECMA-262 (2025) §§28.1.3–9 and 28.1.11–12. The operations below
receive already evaluated arguments. Object identity is required
before any property-key conversion. For defineProperty, descriptor
conversion is sequenced after key conversion. Internal methods are
supplied by the embedding, allowing ordinary and exotic behaviours. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reflection
open Outcome (after Follows)

inductive Method where
  | define | erase | read | own | prototype | has | extensible | prevent | write
  deriving Repr, DecidableEq, Lean.ToExpr

-- Name of the built-in and, for these nine methods, of the associated trap.
def Method.spelling : Method → String
  | .define => "defineProperty"
  | .erase => "deleteProperty"
  | .read => "get"
  | .own => "getOwnPropertyDescriptor"
  | .prototype => "getPrototypeOf"
  | .has => "has"
  | .extensible => "isExtensible"
  | .prevent => "preventExtensions"
  | .write => "set"

inductive Action where
  | define (key : Key) (fields : Properties.Fields)
  | erase (key : Key)
  | read (key : Key) (receiver : Value)
  | own (key : Key)
  | prototype
  | has (key : Key)
  | extensible
  | prevent
  | write (key : Key) (value receiver : Value)
  deriving Repr, Lean.ToExpr

def Action.method : Action → Method
  | .define .. => .define
  | .erase .. => .erase
  | .read .. => .read
  | .own .. => .own
  | .prototype => .prototype
  | .has .. => .has
  | .extensible => .extensible
  | .prevent => .prevent
  | .write .. => .write

structure Ops (S : Type) where
  conversion : Conversion.Operations S
  toPrimitive : SymbolId
  render : Conversion.StringKey.Render
  attributes : Properties.Hooks S
  dispatch : Heap S → ObjectId → Action → Option (Outcome S Value)

-- The target is passed separately. Missing value and attributes use
-- undefined. Explicit undefined and an omitted receiver differ.
structure Input where
  key : Value := .undef
  second : Option Value := none
  third : Option Value := none
  deriving Repr, Lean.ToExpr

def input : List Value → Input
  | [] => {}
  | [k] => ⟨k,none,none⟩
  | [k,v] => ⟨k,some v,none⟩
  | k::v::r::_ => ⟨k,some v,some r⟩

inductive Plan where
  | plain (action : Action)
  | keyed (k : Value) (build : Key → Action)
  | define (k attributes : Value)

def plan (i : ObjectId) (v : Input) : Method → Plan
  | .define => .define v.key (v.second.getD .undef)
  | .erase => .keyed v.key .erase
  | .read => .keyed v.key (fun k => .read k (v.second.getD (.object i)))
  | .own => .keyed v.key .own
  | .prototype => .plain .prototype
  | .has => .keyed v.key .has
  | .extensible => .plain .extensible
  | .prevent => .plain .prevent
  | .write => .keyed v.key (fun k => .write k (v.second.getD .undef) (v.third.getD (.object i)))

variable {S : Type}

def Ops.key (op : Ops S) (h : Heap S) (v : Value) :=
  Conversion.StringKey.run op.render op.conversion op.toPrimitive h v

def Ops.beginCall (op : Ops S) (h : Heap S) (i : ObjectId) : Plan → Option (Outcome S Value)
  | .plain a => op.dispatch h i a
  | .keyed v build => after (op.key h v) (fun k t => op.dispatch t i (build k))
  | .define v attrs => after (op.key h v) fun k t =>
    after (Properties.toDescriptor op.attributes t t.nodes.length attrs)
      (fun d u => op.dispatch u i (.define k d))

def run (op : Ops S) (h : Heap S) (m : Method) (target : Value) (args : List Value) :
    Option (Outcome S Value) :=
  match target with
  | .object i => op.beginCall h i (plan i (input args) m)
  | _ => some (.typeError,h)

def DescriptorRead (op : Ops S) (h : Heap S) (v : Value) (out : Outcome S Properties.Fields) : Prop :=
  match v with
  | .object i => Properties.Converts op.attributes i h.nodes.length h {} Properties.order out
  | _ => out = (.typeError,h)

def Ops.KeyRead (op : Ops S) (h : Heap S) (v : Value) :=
  Conversion.StringKey.Converts op.render op.conversion op.toPrimitive h v

def Called (op : Ops S) (h : Heap S) (i : ObjectId) (p : Plan) (out : Outcome S Value) : Prop :=
  match p with
  | .plain a => op.dispatch h i a = some out
  | .keyed v build => Follows (op.KeyRead h v)
      (fun k t result => op.dispatch t i (build k) = some result) out
  | .define v attrs => Follows (op.KeyRead h v) (fun k t result =>
      Follows (DescriptorRead op t attrs)
        (fun d u done => op.dispatch u i (.define k d) = some done) result) out

def Executes (op : Ops S) (h : Heap S) (m : Method) (target : Value) (args : List Value)
    (out : Outcome S Value) : Prop :=
  match target with
  | .object i => Called op h i (plan i (input args) m) out
  | _ => out = (.typeError,h)

end JsProof.Objects.Reflection
