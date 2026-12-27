import Test262UpdateCoerceRead

/-!
Install methods in source order. Fresh return objects are allocated only
when the corresponding method actually runs. A call checks the function
identity, receiver and empty argument list before evaluating its body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)


def Body.invoke (h : World) : Body → Outcome State V
  | .primitive v => (.normal v,h)
  | .allocate =>
    let (obj,t) := ObjectBox.literalObject h []
    (.normal obj,t)
  | .raise s => (.throwValue (.primitive (.text s)),h)

structure Install where
  receiver : ObjectId
  methods : List (ObjectId × Body)
  heap : World

def fresh (h : World) : Install :=
  let (id,t) := h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  ⟨id,[],t⟩

def Install.putMethod (k : Key) (i : Install) : Option Body → Option Install
  | none => some i
  | some body => do
    let o ← i.heap.node i.receiver
    guard (o.own k).isNone
    let (.object fn,t) := ObjectBox.generated i.heap .undef | none
    let h := t.setNode i.receiver (o.put k (.fresh (.object fn)))
    return ⟨i.receiver,(fn,body)::i.methods,h⟩

def Shape.install (h : World) (s : Shape) : Option Install := do
  let i ← (fresh h).putMethod Conversion.valueOfKey s.valueOf
  let j ← i.putMethod Conversion.toStringKey s.toString
  return { j with heap := put j.heap "object" (.object j.receiver) }

def Install.find (i : Install) (fn : ObjectId) : Option Body :=
  (i.methods.find? (fun pair => pair.1 == fn)).map Prod.snd

def Install.call (i : Install) (h : World) (target receiver : V) (args : List V) :
    Option (Outcome State V) := do
  guard (decide (receiver = .object i.receiver))
  guard args.isEmpty
  let .object fn := target | none
  if let some body := i.find fn then return body.invoke h
  Update.call Update.representative h target receiver args

def Install.ops (i : Install) : Conversion.Operations State :=
  {Update.conversion Update.representative with call := i.call}

def Install.actions (i : Install) : Objects.Update.Actions State Update.Ref Update.Ref :=
  {Update.actions ⟨"object",[]⟩ with arithmetic :=
    {Compound.arithmetic with conversion := i.ops}}

theorem own_call {i : Install} {fn : ObjectId} {body : Body} (h : World)
    (registered : i.find fn = some body) :
    i.ops.call h (.object fn) (.object i.receiver) [] = some (body.invoke h) := by
  change i.call h (.object fn) (.object i.receiver) [] = _
  rw [Install.call,decide_eq_true (rfl : Value.object i.receiver = .object i.receiver)]
  exact repack rfl (repack rfl (by rw [registered]; rfl))

theorem fresh_result (h : World) :
    Body.invoke h .allocate = (.normal (.object h.nodes.length),
      (h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}).2) ∧
      h.node h.nodes.length = none :=
  ⟨rfl,Heap.allocate_fresh h {}⟩

theorem installed {s : Shape} {h : World} {i : Install} (ok : s.install h = some i) :
    ObjectBox.lookup i.heap "object" = some (.object i.receiver) := by
  unfold Shape.install at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,done⟩ := unpack ok
  cases done
  rfl

theorem retained {s : Shape} {h : World} {i : Install} (ok : s.install h = some i) :
    i.actions.resolve i.heap = some (.normal (.cell "object"),i.heap) ∧
    i.actions.read i.heap (.cell "object") =
      some (.normal (.cell "object",.object i.receiver),i.heap) := by
  have read := installed ok
  constructor
  · change (do let ref ← Update.target i.heap ⟨"object",[]⟩
               return (Objects.Completion.normal ref,i.heap)) = _
    rw [Update.target]
    dsimp only
    rw [read]; rfl
  · change (do let v ← ObjectBox.lookup i.heap "object"
               return (Objects.Completion.normal (Update.Ref.cell "object",v),i.heap)) = _
    rw [read]; rfl
end JsProof.Test262.UpdateCoerce
