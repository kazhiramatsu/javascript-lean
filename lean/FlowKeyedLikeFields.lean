import FlowKeyedConstructorBuild
import FlowKeyedCombineCommands
import Test262KeyedLike

/-!
Install each property in source order. Ordinary object and class
members differ in enumerability. Array properties use ordinary Set
and class size is an inherited accessor rather than a data property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedLikeComposition
open Objects Flow.Linear KeyedLike
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedTable (Binding)
open KeyedCombine (Call)
open KeyedConstructorComposition (patch patch_eq fresh fresh_eq)
open KeyedConstruction (ask_store)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedLike.State} {a u : KeyedTable.State} {h : World}
  {i : ObjectId} {v : V} {arg : Instance} {r : Keyed.Record} {table : Keyed.Table}
  {c : Call} {fuel : Nat} {cmd : Cmd} {xs ys : List Cmd} {p : KeyedLike.Program}
  {strict helpers : Bool}


def putField (style : Style) (i : ObjectId) (k : Key) (v : V) : Code World Unit :=
  match style with
  | .object => update fun h => ClassBuild.define h i k (.fresh v)
  | .array _ => patch i k v
  | .instanceOfClass => update fun h => ClassBuild.define h i k (.data v true false true)

theorem put_eq (style : Style) (i : ObjectId) (k : Key) (v : V) (h : World) :
    store (putField style i k v) h = KeyedLike.write style h i k v := by
  cases style with
  | array => exact patch_eq ..
  | _ => exact update_eq ..

def installSize (shape : Shape) (i : ObjectId) : Code World (Option ObjectId) :=
  match shape.style with
  | .instanceOfClass =>
    (fresh (ObjectBox.functionObject 0)).bind fun fn =>
    (update fun h => ClassBuild.define h i Keyed.sizeKey
      (.accessor (some fn) none false true)).bind fun _ => .done (some fn)
  | _ =>
    (putField shape.style i Keyed.sizeKey (.primitive (.number shape.count))).bind
      fun _ => .done none

theorem size_eq (shape : Shape) (i : ObjectId) (h : World) :
    effect (installSize shape i) h = KeyedLike.size shape h i := by
  unfold installSize KeyedLike.size
  cases shape.style with
  | instanceOfClass =>
    dsimp only
    rw [Flow.Linear.sequence,fresh_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [resume,update_eq];rfl
  | _ =>
    dsimp only
    rw [resume,put_eq];rfl

def install (style : Style) (i : ObjectId) (k : Key) : Code World ObjectId :=
  (fresh (ObjectBox.functionObject 0)).bind fun fn =>
  (putField style i k (.object fn)).bind fun _ => .done fn

theorem install_eq (style : Style) (i : ObjectId) (k : Key) (h : World) :
    effect (install style i k) h = method style h i k := by
  rw [install,Flow.Linear.sequence,fresh_eq,method]
  dsimp only [Bind.bind,Option.bind]
  rw [resume,put_eq];rfl

end JsProof.Test262.KeyedLikeComposition
