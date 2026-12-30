import Test262DecoratorGroupsStore

/-!
Auto-accessors allocate separate getter and setter functions with a
common captured Private Name. No instance is constructed while a class
declaration or expression creates its prototype. The additional
receiver law covers the subsequent zero-initializer field transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Objects
open JsProof.Values (Datum Text)
open Classes (Store)

structure Accessor where
  name : Label
  owner : Class
  getter : ObjectId
  setter : ObjectId
  deriving Repr

def Accessor.address (a : Accessor) (receiver : ObjectId) : Classes.Address :=
  ⟨receiver,a.owner.ctor,a.name.spell ++ " accessor storage"⟩

def Accessor.descriptor (a : Accessor) : Descriptor :=
  .accessor (some a.getter) (some a.setter) false true

def Accessor.define (a : Accessor) (w : World) :=
  w.install a.owner.proto (.string a.name.units) a.descriptor

def autoOne (owner : Class) (w : World) (n : Label) : Accessor × World :=
  let (getterId,t) := w.allocate (functionObject ([103,101,116,32] ++ n.units) 0)
  let (setterId,u) := t.allocate (functionObject ([115,101,116,32] ++ n.units) 1)
  (⟨n,owner,getterId,setterId⟩,u)

def captureAuto (owner : Class) : World → List Label → List Accessor × World
  | w,[] => ([],w)
  | w,n::ns =>
    let (a,t) := autoOne owner w n
    let (rest,u) := captureAuto owner t ns
    (a::rest,u)

def defineAuto : World → List Accessor → Option World
  | w,[] => some w
  | w,a::as => do defineAuto (← a.define w) as

theorem auto_functions (owner : Class) (w : World) (n : Label) :
    (autoOne owner w n).1.getter = w.heap.nodes.length ∧
    (autoOne owner w n).1.setter = w.heap.nodes.length + 1 := by
  refine ⟨rfl,?_⟩
  change (w.heap.nodes ++ [functionObject ([103,101,116,32] ++ n.units) 0]).length = _
  rw [List.length_append]
  rfl

theorem captured_auto (k : Class) (w : World) (ns : List Label) :
    (captureAuto k w ns).1.map Accessor.name = ns ∧
    (captureAuto k w ns).2.heap.extra = w.heap.extra := by
  induction ns generalizing w with
  | nil => exact ⟨rfl,rfl⟩
  | cons n ns ih =>
    obtain ⟨names,mem⟩ := ih (autoOne k w n).2
    exact ⟨congrArg (List.cons n) names,mem⟩

theorem defined_auto {a : Accessor} {w t : World} (ok : a.define w = some t) :
    ClassDefinition.Defined w.heap a.owner.proto (.string a.name.units)
      (.accessor (some a.getter) (some a.setter) false true) t.heap := installed ok

def initializeBacking (a : Accessor) (r : ObjectId) (h : Store) : Outcome Classes.Memory Unit :=
  Classes.install h (a.address r) (.field .undef)

def noCallback : Classes.Apply := fun _ _ _ _ => none

def readAuto (a : Accessor) (r : ObjectId) (h : Store) :=
  Classes.privateRead noCallback h (a.address r)

def writeAuto (a : Accessor) (r : ObjectId) (v : Datum) (h : Store) :
    Option Classes.Computed :=
  (Classes.privateWrite noCallback h (a.address r) v).map fun out => out.map (fun _ => .undef)

/-- The descriptor lives on the prototype. Access only succeeds for
    initialized receivers, and a successful setter returns undefined. -/
theorem deferred (a : Accessor) (r : ObjectId) (h : Store) (v : Datum)
    (fresh : Classes.findSlot h (a.address r) = none) :
    readAuto a r h = some (.typeError,h) ∧ writeAuto a r v h = some (.typeError,h) ∧
    ∃ u t, initializeBacking a r h = (.normal (),u) ∧
      readAuto a r u = some (.normal .undef,u) ∧
      writeAuto a r v u = some (.normal .undef,t) ∧
      readAuto a r t = some (.normal v,t) := by
  have bad := Classes.wrong_brand noCallback h _ v fresh
  refine ⟨bad.1,?_,Classes.putSlot h (a.address r) (.field .undef),
    Classes.putSlot (Classes.putSlot h (a.address r) (.field .undef)) (a.address r) (.field v),
    ?_,?_,?_,?_⟩
  · unfold writeAuto
    rw [bad.2.1]
    rfl
  · unfold initializeBacking Classes.install
    rw [fresh]
  · unfold readAuto Classes.privateRead
    rw [Classes.find_put]
  · unfold writeAuto
    rw [(Classes.field_roundtrip noCallback _ _ _ _ (Classes.find_put ..)).1]
    rfl
  · unfold readAuto Classes.privateRead
    rw [Classes.find_put]

end JsProof.Test262.DecoratorGroups
