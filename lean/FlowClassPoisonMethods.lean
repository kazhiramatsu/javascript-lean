import FlowClassOrdinaryTag
import FlowClassPoisonRealm

/-! The two methods have one home. GetValue receives that home as
    receiver, and the call receives it as this, including @@toStringTag. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperPoison.PoisonFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer make layout Dispatcher)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open Flow.OrdinaryAccess (get get_iff set set_iff)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test onBlocked)
open Flow.Effect (Implements)

def table (mode : LayoutMode) : Code Unit :=
  (make (ObjectBox.functionObject 0)).bind fun a =>
  (make (ObjectBox.functionObject 0)).bind fun b =>
  let o : Object := {prototype := some root}
  let obj := (o.put (key "superExpression") (.fresh (.object a))).put
    (key "superIdentifierName") (.fresh (.object b))
  (make obj).bind fun i =>
  insist (decide (i = home mode)) (.done ())

theorem table_effect (mode) :
    effect (table mode) (ready mode) = some ((),methods mode) := by
  unfold table
  have identity : ∀ o h, effect (make o) h = some (h.allocate o) := fun _ _ => rfl
  rw [sequence,identity]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,identity]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,identity]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rcases mode with ⟨b,s⟩
  cases b <;> cases s <;> rfl

def readTag (msg : Text) : Flow.OrdinaryTag.Reader State Empty Empty :=
  fun i k v => .read fun h => get (fire msg) i k v h.nodes.length

theorem reads (msg) : Flow.OrdinaryTag.Reads machine (tagging msg) (readTag msg) := by
  intro i k v h out t
  rw [readTag,Flow.Runs.read_iff]
  exact get_iff (dispatch msg) i k v h.nodes.length

def tagCall (msg : Text) (fn self : V) : Code Answer :=
  insist (decide (fn = .object tagMethod))
    (Flow.OrdinaryTag.compile (tagging msg) (readTag msg) self)

theorem tagCall_iff (msg fn self) :
    Implements machine (tagCall msg fn self) (fun h => invoke msg h fn self) := by
  intro h out t
  change _ ↔ invoke msg h fn self = _
  rw [tagCall,invoke]
  cases decide (fn = .object tagMethod) with
  | false => exact Implements.blocked _
  | true => exact Flow.OrdinaryTag.compiled (reads msg) self

def inherited (mode : LayoutMode) (msg source : Text) : Code Answer :=
  Flow.OrdinaryReference.evaluate (ops msg) (fire msg) (home mode)
    (.done (.normal (.object (home mode))))
    (.done (.normal (.primitive (.text (lower source)))))

theorem inherited_effect (mode msg source) :
    effect (inherited mode msg source) (methods mode) = expression mode msg source :=
  effect_of_implements (Flow.OrdinaryReference.evaluate_iff (ops := ops msg)
    (home mode) (dispatch msg) (Implements.done _) (Implements.done _)) _

def called (mode : LayoutMode) (msg : Text) : Code Answer :=
  Flow.OrdinarySuper.call (ops msg) (fire msg) (home mode)
    (.done (.normal (.object (home mode))))
    (.done (.normal (GeneratorMeta.str "toString"))) (tagCall msg)

theorem called_effect (mode msg) :
    effect (called mode msg) (methods mode) = identifier mode msg :=
  effect_of_implements (Flow.OrdinarySuper.call_iff (ops := ops msg)
    (invoke := invoke msg) (home mode) (dispatch msg) (Implements.done _)
    (Implements.done _) (tagCall_iff msg)) _

end JsProof.Test262.SuperPoison.PoisonFlow
