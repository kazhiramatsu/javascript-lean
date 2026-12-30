import Test262SymbolDescriptor
import Test262ConstantProbe
import Test262GeneratorMetaRealm

/-! A table of ordinary accessor locations. The getter's name comes
from its property key and the getter prefix. Its identity depends on
the owner, including for constructors sharing the same symbol key. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.SpeciesMeta
open Objects
open Values (Text Datum)
open PrimitiveHome (key address)
open Symbols (Constant)

inductive Family where
  | array | map | promise | regexp | set
  deriving Repr, Lean.ToExpr, DecidableEq

def Family.name : Family → String
  | .array => "Array"
  | .map => "Map"
  | .promise => "Promise"
  | .regexp => "RegExp"
  | .set => "Set"

def Family.index : Family → Nat
  | .array => 0
  | .map => 1
  | .promise => 2
  | .regexp => 3
  | .set => 4

def Family.arity : Family → Nat
  | .array | .promise => 1
  | .regexp => 2
  | .map | .set => 0

def families : List Family := [.array,.map,.promise,.regexp,.set]

inductive Accessor where
  | dotAll | flags | global | hasIndices | ignoreCase | multiline | source
  | sticky | unicode | unicodeSets
  deriving Repr, Lean.ToExpr, DecidableEq

def Accessor.name : Accessor → String
  | .dotAll => "dotAll"
  | .flags => "flags"
  | .global => "global"
  | .hasIndices => "hasIndices"
  | .ignoreCase => "ignoreCase"
  | .multiline => "multiline"
  | .source => "source"
  | .sticky => "sticky"
  | .unicode => "unicode"
  | .unicodeSets => "unicodeSets"

def Accessor.index : Accessor → Nat
  | .dotAll => 0
  | .flags => 1
  | .global => 2
  | .hasIndices => 3
  | .ignoreCase => 4
  | .multiline => 5
  | .source => 6
  | .sticky => 7
  | .unicode => 8
  | .unicodeSets => 9

def accessors : List Accessor :=
  [.dotAll,.flags,.global,.hasIndices,.ignoreCase,.multiline,.source,.sticky,.unicode,.unicodeSets]

inductive Site where
  | species (ctor : Family)
  | field (prop : Accessor)
  deriving Repr, Lean.ToExpr, DecidableEq

def root := address .current .global
def base := address .current .objectProto
def fnProto := address .current .functionProto
def symbol := address .current .symbol
def offset := Symbols.world.nodes.length

def Family.id (f : Family) := offset + f.index
def Family.proto (f : Family) := offset + 5 + f.index

def Site.owner : Site → ObjectId
  | .species f => f.id
  | .field _ => Family.regexp.proto

def Site.getter : Site → ObjectId
  | .species f => offset + 10 + f.index
  | .field p => offset + 15 + p.index

def Site.property : Site → Key
  | .species _ => .symbol Constant.species.id
  | .field p => key p.name

def Site.title : Site → String
  | .species _ => "get [Symbol." ++ Constant.species.name ++ "]"
  | .field p => "get " ++ p.name

def Site.desc (s : Site) := Descriptor.accessor (some s.getter) none false true
def Site.entry (s : Site) := (s.property,s.desc)
def Site.fn (s : Site) := GeneratorMeta.fn fnProto s.title 0
def Site.value (s : Site) := Objects.Value.primitive (.text (Assignments.ascii s.title))

theorem distinct (f g : Family) (ne : f ≠ g) :
    (Site.species f).getter ≠ (Site.species g).getter := by
  cases f <;> cases g <;> first | exact False.elim (ne rfl) | decide

end JsProof.Test262.SpeciesMeta
