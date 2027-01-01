import FlowClassStaticInstall
import FlowClassExtendsReject

/-! Dispatch static getters after the class binding and subsequent
    initializations. A conditional getter sees the current flag.
    A throwing getter allocates the same observable error. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassStatic.StaticFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test isolate isolate_eq Cell)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.Properties (Fields)
open Flow.Linear.Commands (receipt)
open SuperMethod.MethodFlow renaming Code → Instruction
open ClassExtends.ExtendsFlow (poison poison_iff)
open SuperMethod.MethodFlow (Dispatcher)

def dispatch (s : StateAfter) : Dispatcher := fun fn self args =>
  match s.find fn with
  | some ⟨_,.getter,.conditional value msg⟩ => .read fun h =>
    if decide (ObjectBox.lookup h "isDefined" = some (flag true)) then
      .done (.normal (.primitive (.text value)))
    else poison msg fn self args
  | some ⟨_,.getter,.throws msg⟩ => poison msg fn self args
  | some ⟨_,.getter,.empty⟩ => .done (.normal .undef)
  | _ => .done (.throwValue .undef)

theorem dispatch_iff (s) :
    Flow.OrdinaryAccess.Dispatches machine (dispatch s) (call s) := by
  intro fn recv args h out t
  change _ ↔ some (call s fn recv args h) = some (out,t)
  rw [dispatch,call]
  cases s.find fn with
  | none => exact Flow.Effect.Implements.done _
  | some entry =>
    rcases entry with ⟨id,kind,body⟩
    cases kind with
    | getter =>
      cases body with
      | conditional value msg =>
        dsimp only
        rw [Flow.Runs.read_iff]
        cases decide (ObjectBox.lookup h "isDefined" = some (flag true)) with
        | true => exact Flow.Effect.Implements.done _
        | false => exact poison_iff msg fn recv args
      | throws msg => exact poison_iff msg fn recv args
      | _ => exact Flow.Effect.Implements.done _
    | _ => exact Flow.Effect.Implements.done _

def access (s : StateAfter) (id : ObjectId) (k : Values.Text) :
    Instruction (Objects.Completion V) :=
  .read fun h => Flow.OrdinaryAccess.get (dispatch s) id (.string k) (.object id) h.nodes.length

theorem access_effect (s id k) :
    effect (access s id k) s.heap = ClassStatic.access s id k := by
  rw [access,effect]
  exact effect_of_implements (Flow.OrdinaryAccess.get_iff (dispatch_iff s) ..) _

def read (s : StateAfter) (id : ObjectId) (k : Values.Text) (expected : V) :
    Instruction Unit :=
  (access s id k).bind fun
    | .normal v => insist (decide (v = expected)) (.done ())
    | _ => .blocked "abrupt static access"

theorem read_effect (s id k v) :
    effect (read s id k v) s.heap = (ClassStatic.observe s id (.read k v)).map receipt := by
  rw [read,sequence,access_effect,ClassStatic.observe]
  cases ClassStatic.access s id k with
  | none => rfl
  | some r =>
    rcases r with ⟨status,t⟩
    cases status with
    | normal w =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (w = v) <;> rfl
    | _ => rfl

def typeOf (s : StateAfter) (id : ObjectId) (k result : Values.Text) : Instruction Unit :=
  (access s id k).bind fun
    | .normal (.object fn) => fetch (s.find fn) fun _ =>
      insist (decide (str "function" = .primitive (.text result))) (.done ())
    | _ => .blocked "expected static function"

theorem type_effect (s id k result) :
    effect (typeOf s id k result) s.heap =
      (ClassStatic.observe s id (.typeof k result)).map receipt := by
  rw [typeOf,sequence,access_effect,ClassStatic.observe]
  cases ClassStatic.access s id k with
  | none => rfl
  | some r =>
    rcases r with ⟨status,t⟩
    cases status with
    | normal w =>
      cases w with
      | object fn =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases s.find fn with
        | none => rfl
        | some entry =>
          dsimp only [fetch,Option.bind_some]
          cases decide (str "function" = .primitive (.text result)) <;> rfl
      | _ => rfl
    | _ => rfl

end JsProof.Test262.ClassStatic.StaticFlow
