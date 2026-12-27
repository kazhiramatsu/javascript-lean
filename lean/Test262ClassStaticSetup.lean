import Test262ClassStaticRead

/-!
Evaluate the property name first. Function installation allocates a
callable but never runs its body. The field language here has at most one
static field with a constant initializer, so delayed initialization has
no intervening fields, static blocks or computed expressions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassStatic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Properties (Fields Applies)
open ObjectBox (Brand)

def ordinaryParent : Parent := ⟨Brand.function.prototype,some Brand.ordinary.prototype⟩

def Name.resolve (h : World) : Name → Option Key
  | .fixed name => some (.string name)
  | .variable id => do
    let .primitive (.text text) ← ObjectBox.lookup h id | none
    return .string text

def Kind.arity : Kind → Nat
  | .setter => 1
  | _ => 0

def Kind.request (fn : ObjectId) : Kind → Fields
  | .getter => {getter := some (some fn),enumerable := some false,configurable := some true}
  | .setter => {setter := some (some fn),enumerable := some false,configurable := some true}
  | .method | .generator => .full (ClassDefinition.method fn)

def Kind.allocate (h : World) (kind : Kind) : ObjectId × World :=
  if kind = .generator then
    let (p,t) := h.allocate {prototype := some Brand.ordinary.prototype}
    t.allocate ((ObjectBox.functionObject 0).put (key "prototype") (.data (.object p) true false false))
  else h.allocate (ObjectBox.functionObject kind.arity)

structure Entry where
  id : ObjectId
  kind : Kind
  code : Code

structure StateAfter where
  heap : World
  functions : List Entry := []

def Body.prepare (s : StateAfter) : Body → Fields × StateAfter
  | .field v => (.full (.fresh v),s)
  | .fn kind code =>
    let (id,h) := kind.allocate s.heap
    (kind.request id,⟨h,⟨id,kind,code⟩::s.functions⟩)

theorem prepared (s : StateAfter) (b : Body) :
    (b.prepare s).1.configurable = some true ∧ (b.prepare s).1.valid = true ∧
    (b.prepare s).2.heap.extra = s.heap.extra := by
  cases b with
  | field => exact ⟨rfl,rfl,rfl⟩
  | fn kind _ => cases kind <;> exact ⟨rfl,rfl,rfl⟩

theorem preserved {s : StateAfter} {id : ObjectId} {o : Object}
    (node : s.heap.node id = some o) (b : Body) :
    (b.prepare s).2.heap.node id = some o := by
  cases b with
  | field _ => exact node
  | fn kind _ =>
    cases kind with
    | generator => exact Heap.allocate_preserves (Heap.allocate_preserves node _) _
    | _ => exact Heap.allocate_preserves node _

def define (s : StateAfter) (id : ObjectId) (el : Element) :
    Option (Objects.Completion V × StateAfter) := do
  let k ← el.name.resolve s.heap
  let (d,next) := el.body.prepare s
  let (out,t) ← Properties.applyOne .object next.heap id k d
  return (out,{next with heap := t})

def Defines (s : StateAfter) (id : ObjectId) (el : Element)
    (out : Objects.Completion V) (t : StateAfter) :=
  ∃ k, el.name.resolve s.heap = some k ∧
    let pair := el.body.prepare s
    Applies .object pair.2.heap id k pair.1 (out,t.heap) ∧ pair.2.functions = t.functions

theorem define_iff {s t : StateAfter} {id : ObjectId} {el : Element} {out : Objects.Completion V} :
    define s id el = some (out,t) ↔ Defines s id el out t := by
  constructor
  · intro ok
    obtain ⟨k,name,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
    cases done
    exact ⟨k,name,Properties.applyOne_iff.mp ran,rfl⟩
  · rintro ⟨k,name,ran,same⟩
    refine repack name (repack (Properties.applyOne_iff.mpr ran) ?_)
    cases t
    cases same
    rfl

theorem Defines.pure {s t : StateAfter} {id : ObjectId} {el : Element} {out : Objects.Completion V}
    (ok : Defines s id el out t) : t.heap.extra = s.heap.extra := by
  obtain ⟨_,_,applied,_⟩ := ok
  exact applied.frame.1.trans (prepared s el.body).2.2
end JsProof.Test262.ClassStatic
