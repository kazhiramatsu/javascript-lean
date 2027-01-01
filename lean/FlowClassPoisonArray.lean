import FlowClassPoisonRealm

/-! The implicit constructor forwards the original argument list. The
    array prototype is taken from newTarget through ordinary [[Get]],
    independently of the legacy string-keyed accessor. -/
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

abbrev Result := Except Unit ObjectId

def allocate (args : List V) (proto : ObjectId) : Code Result :=
  match Arrays.construct (some proto) args with
  | none => .done (.error ())
  | some o =>
    (make o).bind fun id =>
    .read fun t =>
    .write {t with extra := {t.extra with arrays := id::t.extra.arrays}} (.done (.ok id))

def construct (msg : Text) (fn : ObjectId) (args : List V) (target : ObjectId) : Code Result :=
  if fn == arrayParent.ctor then
    .read fun h =>
    onBlocked
      ((get (fire msg) target (key "prototype") (.object target) h.nodes.length).bind fun
        | .normal (.object i) => allocate args i
        | _ => .write h (.done (.error ())))
      (.done (.error ()))
  else .done (.error ())

theorem construct_effect (msg fn args target h) :
    effect (construct msg fn args target) h = some (arrayConstruct msg h fn args target) := by
  rw [construct,arrayConstruct]
  cases fn == arrayParent.ctor with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,effect,onBlocked,effect,Flow.Linear.resume_effect,
      sequence,effect_of_implements (get_iff (dispatch msg) ..)]
    dsimp only
    cases Objects.get (calls msg) h target (key "prototype") (.object target) h.nodes.length with
    | none => rfl
    | some pair =>
      rcases pair with ⟨x,t⟩
      cases x with
      | normal v =>
        cases v with
        | object i =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [allocate]
          cases Arrays.construct (some i) args <;> rfl
        | _ => rfl
      | _ => rfl

def forward (mode : LayoutMode) (msg : Text) (n : Nat) (target : ObjectId) :=
  Flow.Constructor.invoke ((classOps mode msg).ops [num n]) (.done (.ok [num n]))
    (construct msg) target

theorem forward_effect (mode msg n target h) :
    effect (forward mode msg n target) h =
      some (DefaultDerived.run (classOps mode msg) [num n] target h) :=
  Flow.Constructor.invoke_effect (ops := (classOps mode msg).ops [num n])
    (args := .done (.ok [num n])) (fun _ => rfl) (construct_effect msg) _ _

theorem forwarded {mode msg n target h id t} :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (forward mode msg n target) h)
      (Flow.VM.start (.done (.normal id)) t) ↔
    DefaultDerived.Returned (classOps mode msg) [num n] target h id t := by
  rw [Flow.Linear.trace_iff,forward_effect,Option.some.injEq,DefaultDerived.returned_iff]

end JsProof.Test262.SuperPoison.PoisonFlow
