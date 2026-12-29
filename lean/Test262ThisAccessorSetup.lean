import Test262ThisForward
import Test262ObjectBoxValues
import ObjectDefineOwn

/-!
AccessorMethodDefinitions create enumerable configurable descriptors. A fresh descriptor passed to Object.defineProperty omits both flags, so both default to false. Exact source guards prevent confusable property names on the generic Script fragment. The x binding is a projection of a fresh ordinary mutable global var.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisAccessor
open GeneratorMeta (V key ascii num str flag unpack repack)
open ObjectBox (World Brand realm put initial)
open Objects (ObjectId Object Descriptor Key)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

inductive Op where
  | read | write (old incoming : Nat)
  deriving Lean.ToExpr

inductive Source where
  | literal | define | prototype
  deriving Lean.ToExpr, DecidableEq

def fields (syntactic : Bool) (op : Op) (i : ObjectId) : Objects.Properties.Fields :=
  let flag := if syntactic then some true else none
  let base : Objects.Properties.Fields := {enumerable := flag,configurable := flag}
  match op with
  | .read => {base with getter := some (some i)}
  | .write _ _ => {base with setter := some (some i)}

def desc (syntaxFlag : Bool) (op : Op) (i : ObjectId) : Descriptor :=
  match op with
  | .read => .accessor (some i) none syntaxFlag syntaxFlag
  | .write _ _ => .accessor none (some i) syntaxFlag syntaxFlag

theorem definition (o : Object) (k : Key) (fresh : o.own k = none) (ext : o.extensible = true)
    (op : Op) (syntaxFlag : Bool) (i : ObjectId) :
    Objects.Properties.Applied o k (fields syntaxFlag op i) (o.put k (desc syntaxFlag op i)) := by
  apply Objects.Properties.define_iff.mp
  rw [Objects.Properties.define,fresh,ext]
  have done : Objects.Properties.validate true none (fields syntaxFlag op i) =
      some (desc syntaxFlag op i) := by cases op <;> cases syntaxFlag <;> rfl
  rw [done,Option.map_some,Objects.Properties.install,fresh,ite_eq_right (by intro eq;cases eq)]

def global := initial.nodes.length
def freshObject : Object := {prototype := some Brand.ordinary.prototype}
def base : World := (initial.allocate freshObject).2

def Source.slot : Source → Key
  | .prototype => key "x"
  | _ => key "foo"

def Source.location : Source → ObjectId × World
  | .prototype => (Brand.ordinary.prototype,base)
  | _ => base.allocate freshObject

def functionName (source : Source) (op : Op) :=
  let role := match op with | .read => "get" | .write .. => "set"
  if source = .literal then role ++ " foo" else role

/-- Project an ordinary function onto its observable name, length and
callability. The receiver-dependent behavior is defined by the handler. -/
def typed (source : Source) (op : Op) (h : World) : ObjectId × World :=
  let arity := match op with | .read => 0 | .write .. => 1
  let object := (ObjectBox.functionObject arity).put (key "name")
    (.data (str (functionName source op)) false false true)
  let (i,t) := h.allocate object
  (i,{t with extra := {t.extra with functions := (i,.undef)::h.extra.functions}})

structure Start where
  owner : ObjectId
  fn : ObjectId
  heap : World

def setup (source : Source) (op : Op) : Option Start := do
  let (owner,h) := source.location
  let (fn,t) := typed source op h
  guard (ObjectBox.callable t fn)
  let o ← t.node owner
  let updated ← Objects.Properties.define o source.slot (fields (decide (source = .literal)) op fn)
  let u := t.setNode owner updated
  let s := match op with
    | .read => u
    | .write old _ => put u "x" (num old)
  pure ⟨owner,fn,s⟩

def initialValue : Op → Option V
  | .read => none
  | .write old _ => some (num old)

theorem installed (source : Source) (op : Op) :
    ∃ start o, setup source op = some start ∧
      start.heap.node start.owner = some o ∧
      o.own source.slot = some (desc (decide (source = .literal)) op start.fn) ∧
      ObjectBox.callable start.heap start.fn = true ∧
      ObjectBox.lookup start.heap "x" = initialValue op ∧
      Objects.search start.heap start.owner source.slot 1 =
        some (some ⟨start.owner,desc (decide (source = .literal)) op start.fn⟩) := by
  cases source <;> cases op <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem created {source op start} (ok : setup source op = some start) :
    let (_,h) := Source.location source
    let (fn,t) := typed source op h
    ∃ before after, t.node start.owner = some before ∧
      Objects.Properties.Applied before source.slot
        (fields (decide (source = .literal)) op fn) after ∧
      start.heap.node start.owner = some after := by
  cases source <;> cases op <;> cases ok <;>
    exact ⟨_,_,rfl,Objects.Properties.define_iff.mp rfl,rfl⟩

end JsProof.Test262.ThisAccessor
