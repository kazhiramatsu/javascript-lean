import ObjectRegExpFlagsAccess
import Test262StringHook

/-! Fresh projection for RegExp literal creation in string protocol calls.
Literal grammar and flag validation precede insertion of [[OriginalFlags]]
and the matcher brand. We never use the text of an assertion as a slot.
Native matcher execution lies beyond this projection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringFlags
open Objects
open Values (Datum Text)
open PrimitiveHome (key)
open StringScripts (World State matchKey proto)
open RegExpFlags (Flag)

def prototype : ObjectId := 23
def matcher : ObjectId := 24
def matchAll : ObjectId := 25
def replace : ObjectId := 26
def accessor : ObjectId := 27

def reading : Flag → ObjectId
  | .indices => 28
  | .global => 29
  | .ignoreCase => 30
  | .multiline => 31
  | .dotAll => 32
  | .unicode => 33
  | .sets => 34
  | .sticky => 35

def builtin (i : ObjectId) := RegExpFlags.order.find? fun f => reading f == i

theorem found (f : Flag) : builtin (reading f) = some f := by cases f <;> rfl

def matchingKey := Key.symbol (StringEdition.symbol .matchAll)
def replacementKey := Key.symbol (StringEdition.symbol .replace)

def origin : Object := proto 0
  ([(matchKey,BoxedBrand.link matcher),(matchingKey,BoxedBrand.link matchAll),
    (replacementKey,BoxedBrand.link replace),
    (Strings.Protocol.flags,.accessor (some accessor) none false true)] ++
    RegExpFlags.order.map fun f => (f.key,.accessor (some (reading f)) none false true))

theorem native (f : Flag) :
    origin.own f.key = some (.accessor (some (reading f)) none false true) := by
  cases f <;> rfl

theorem dispatch_keys :
    origin.own matchKey = some (.data (.object matcher) true false true) ∧
    origin.own matchingKey = some (.data (.object matchAll) true false true) ∧
    origin.own replacementKey = some (.data (.object replace) true false true) ∧
    origin.own Strings.Protocol.flags = some (.accessor (some accessor) none false true) :=
  ⟨rfl,rfl,rfl,rfl⟩

inductive Getter where
  | error
  | fixed (value : Datum)
  | counted (value : Datum)
  | captured
  deriving Lean.ToExpr, Repr

structure Scope where
  slots : List (ObjectId × Text) := []
  callbacks : List (ObjectId × Getter) := []
  captured : Datum := .undef

structure Realm where
  heap : World
  scope : Scope := {}

def initial : Realm :=
  let h := StringScripts.initial
  ⟨{h with nodes := h.nodes ++ (origin :: List.replicate 12 {})},{}⟩

theorem pristine : initial.heap.node prototype = some origin ∧
    initial.heap.nodes.length = 36 ∧ initial.heap.node 6 = some StringHook.errorPrototype :=
  ⟨rfl,rfl,rfl⟩

def original (scope : Scope) (i : ObjectId) :=
  (scope.slots.find? fun p => p.1 == i).map Prod.snd

def literal : Object := proto prototype
  [(key "lastIndex",.data (.primitive (.number .posZero)) true false false)]

def create (r : Realm) (codes : Text) : ObjectId × Realm :=
  let (i,t) := r.heap.allocate literal
  (i,⟨t,{r.scope with slots := (i,codes) :: r.scope.slots}⟩)

theorem fresh (r : Realm) (codes : Text) :
    let out := create r codes
    r.heap.node out.1 = none ∧ out.2.heap.node out.1 = some literal ∧
    original out.2.scope out.1 = some codes ∧
    literal.own (key "lastIndex") = some (.data (.primitive (.number .posZero)) true false false) ∧
    literal.prototype = some prototype := by
  refine ⟨r.heap.allocate_fresh literal,r.heap.node_allocate literal,?_,rfl,rfl⟩
  let i := (r.heap.allocate literal).1
  change ((List.find? (fun p => p.1 == i) ((i,codes) :: r.scope.slots)).map Prod.snd) = _
  have eq : (i == i) = true := Nat.beq_refl _
  rw [List.find?_cons]
  dsimp only
  rw [eq]
  rfl

end JsProof.Test262.StringFlags
