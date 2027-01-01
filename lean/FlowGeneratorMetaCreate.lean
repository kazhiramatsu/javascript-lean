import FlowLinear
import Test262GeneratorMeta

/-!
The prototype is allocated before its function. A computed function name
is supplied by the caller only when the source has no explicit name.
Constructing a plain holder preserves the heap created by its member.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Seen Term Role Frame Body Field Command Event Probe Trial)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMeta (prototypeObject generatorObject objectProto functionProto fn link hidden key)

abbrev Code := Flow.Linear.Code World

def fresh (role : Role) (o : Object) : Code ObjectId :=
  .read fun h => let (i,t) := h.fresh role o; .write t (.done i)

def generator (name : String) (info : GeneratorMeta.Code) : Code ObjectId :=
  (fresh .instanceProto prototypeObject).bind fun p =>
    fresh (.generator info) (generatorObject p name info)

def ordinary (name : String) : Code ObjectId :=
  .read fun h =>
    (fresh .plain {prototype := some objectProto, properties :=
      [hidden "constructor" (.object (h.heap.nodes.length+1)) true]}).bind fun p =>
      fresh .ordinary (fn functionProto name 0 [link p true])

def object (v : Code ObjectId) : Code V := v.bind fun i => .done (.object i)

def member (name : String) : Field → Code V
  | .reference x => .read fun h => fetch (h.read x) .done
  | .method true => object (generator name {})
  | .method false => object (fresh .method (fn functionProto name 0))

def literal : Option (String × Field) → Code V
  | none => object (fresh .plain {prototype := some objectProto})
  | some (name,item) => (member name item).bind fun v =>
      object (fresh .plain {prototype := some objectProto, properties := [(key name,.fresh v)]})

def dynamic (args : List Datum) : Code V :=
  fetch (GeneratorMeta.Dynamic.compile args) fun info => object (generator "anonymous" info)

theorem fresh_eq (r : Role) (o : Object) (s : World) : effect (fresh r o) s = some (s.fresh r o) := rfl

theorem generator_eq (name : String) (info : GeneratorMeta.Code) (s : World) :
    effect (generator name info) s = some (s.generator name info) := rfl

theorem ordinary_eq (name : String) (s : World) :
    effect (ordinary name) s = some (s.ordinary name) := rfl

theorem member_eq (name : String) (item : Field) (s : World) :
    effect (member name item) s = s.member name item := by
  cases item with
  | reference x =>
    rw [member,effect,World.member]
    cases s.read x <;> rfl
  | method star => cases star <;> rfl

theorem literal_eq (item : Option (String × Field)) (s : World) :
    effect (literal item) s = s.literal item := by
  rcases item with _|⟨k,f⟩
  · rfl
  · rw [literal,Flow.Linear.sequence,member_eq,World.literal]
    cases s.member k f <;> rfl

theorem dynamic_eq (args : List Datum) (s : World) :
    effect (dynamic args) s = s.dynamic args := by
  rw [dynamic,World.dynamic]
  cases GeneratorMeta.Dynamic.compile args <;> rfl

end JsProof.Test262.GeneratorMetaComposition
