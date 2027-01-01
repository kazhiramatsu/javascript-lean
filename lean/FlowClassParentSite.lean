import FlowClassDefaultConstruct
import Test262ClassSuperRealm

/-! Static methods live on constructors. Instance methods live on
    prototypes, while this is the separately allocated receiver.
    The child and parent descriptors occupy distinct objects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSuper.ParentFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open ClassDefault.DefaultFlow (create create_effect build build_effect)

def selectReceiver (stat : Bool) (base cls : Layout) : Code ObjectId :=
  if stat then .done cls.ctor
  else build (derived base cls) [] cls.ctor

theorem receiver_effect (stat base cls h) :
    effect (selectReceiver stat base cls) h = receiver stat base cls h := by
  cases stat
  · exact build_effect (derived base cls) [] cls.ctor h
  · rfl

def install (p : Trial) (base : Layout) : Code (ObjectId × ObjectId) :=
  let owner := home p.isStatic base
  .read fun h => fetch (h.node owner) fun obj =>
    (make (ObjectBox.functionObject 0)).bind fun fn =>
    (make (ObjectBox.functionObject 0)).bind fun accessor =>
      let m := obj.put (key "method") (.data (.object fn) true false true)
      let g := m.put (key "x") (.accessor (some accessor) none false true)
      .read fun t => .write (t.setNode owner g) (.done (fn,accessor))

def child (p : Trial) (cls : Layout) : Code ObjectId :=
  let owner := home p.isStatic cls
  .read fun h => fetch (h.node owner) fun obj =>
    (make (ObjectBox.functionObject p.child.arity)).bind fun fn =>
      .read fun t =>
      .write (t.setNode owner (obj.put p.memberKey (p.child.descriptor fn))) (.done fn)

def setup (p : Trial) : Code Site :=
  (create "B" 0 none).bind fun base =>
  (install p base).bind fun pair =>
  (create "C" 0 (some base)).bind fun cls =>
  (child p cls).bind fun fn =>
  (selectReceiver p.isStatic base cls).bind fun self =>
    .read fun t => .done ⟨⟨home p.isStatic cls,self,true⟩,pair.1,pair.2,fn,t⟩

theorem setup_effect (p) :
    effect (setup p) Delete.initial = p.setup.map (fun s => (s,s.heap)) := by
  unfold setup Trial.setup
  rw [sequence,create_effect]
  cases ClassDefault.newClass Delete.initial "B" 0 none with
  | none => rfl
  | some result =>
    rcases result with ⟨base,h⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence]
    unfold install
    dsimp only
    rw [effect]
    cases h.node (home p.isStatic base) with
    | none => rfl
    | some obj =>
      dsimp only [fetch,make,emit,Flow.Plan.bind,effect,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,create_effect]
      generalize ClassDefault.newClass _ "C" 0 (some base) = next
      cases next with
      | none => rfl
      | some result =>
        rcases result with ⟨cls,w⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence]
        unfold child
        dsimp only
        rw [effect]
        cases w.node (home p.isStatic cls) with
        | none => rfl
        | some owner =>
          dsimp only [fetch,make,emit,Flow.Plan.bind,effect,Option.bind_eq_bind,Option.bind_some,
            Trial.memberKey,Trial.name]
          rw [sequence,receiver_effect]
          generalize receiver p.isStatic base cls _ = created
          cases created with
          | none => rfl
          | some result => cases result; rfl

end JsProof.Test262.ClassSuper.ParentFlow
