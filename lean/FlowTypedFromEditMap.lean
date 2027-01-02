import FlowTypedFromEditPorts

/-! VM call schedule for the mapper. The input event precedes any
edit. Number addition runs after that edit and the resumed caller
performs its store against the updated memory. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEditComposition
open TypedFromEdit
open TypedStaticEdit (Image)
open Objects.TypedArrays.Static (Phase End)
open Flow.Linear (Code machine expansion effect sequence fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedStaticGate.Id (ctor src typed fromFn)
variable {h t : Memory} {p : TypedFromEdit.Program} {q : Config} {le : Bool}
open Flow.Linear (onBlocked resume_effect)
open TypedSequencePlans (Handler)
open Values (Number)

def changed (c : Change) (x : Number) : Code Memory Unit :=
  if x.strictEqual (.ofNat c.trigger) then
    .read fun h => edit h.extra.dest c.next fun t =>
      .write (emit {h with extra:={h.extra with dest:=t}} (.edited c.next)) (.done ())
  else .done ()

theorem changed_effect (c : Change) (x : Number) (h : Memory) :
    effect (changed c x) h = (TypedFromEdit.changed c h x >>= fun t => some ((),t)) := by
  rw [changed,TypedFromEdit.changed]
  cases x.strictEqual (.ofNat c.trigger) with
  | false => rfl
  | true =>
    rw [ite_eq_left (Eq.refl true),ite_eq_left (Eq.refl true),effect,edit_effect]
    cases h.extra.dest.edit c.next <;> rfl

def mapper (q : Config) (self : V) (args : List V) : Code Memory (Objects.Completion V) :=
  fetch q.change fun c =>
    match args with
    | [.primitive (.number x),_] => .read fun h =>
      .write (emit h (.mapped self args)) <|
        (changed c x).bind fun _ =>
          fetch (ObjectBox.numeric false x (.ofNat c.delta)) fun y =>
            .done (.normal (.primitive (.number y)))
    | _ => .blocked "unsupported mapper arguments"

theorem mapper_effect (q : Config) (self : V) (args : List V) (h : Memory) :
    effect (mapper q self args) h = TypedFromEdit.apply q h self args := by
  unfold mapper TypedFromEdit.apply
  apply Flow.Linear.lookup_eq
  intro c
  cases args with
  | nil => rfl
  | cons v xs =>
    cases v with
    | object | symbol => rfl
    | primitive d =>
      cases d with
      | number x =>
        cases xs with
        | nil => rfl
        | cons w ys =>
          cases ys with
          | cons => rfl
          | nil =>
            dsimp only
            rw [effect,effect,sequence,changed_effect]
            cases TypedFromEdit.changed c (emit h (.mapped self [.primitive (.number x),w])) x
            · rfl
            · cases ObjectBox.numeric false x (.ofNat c.delta) <;> rfl
      | _ => rfl

def fire (q : Config) (le : Bool) : Handler State := fun fn self args =>
  if fn = mapperId then
    onBlocked (mapper q self args) (Flow.Linear.emit unsupported)
  else Flow.Linear.emit (call q le fn self args)

theorem fire_effect (q : Config) (le : Bool) (fn : Nat) (self : V) (args : List V) (h : Memory) :
    effect (fire q le fn self args) h = some (call q le fn self args h) := by
  rw [fire]
  by_cases act : fn = mapperId
  · rw [ite_eq_left act,onBlocked,effect,resume_effect,mapper_effect,Flow.Linear.emit_effect]
    unfold call attempt
    rw [ite_eq_left act]
    cases TypedFromEdit.apply q h self args with
    | none => rfl
    | some t => cases t; rfl
  · rw [ite_eq_right act,Flow.Linear.emit_effect]

theorem dispatches (q : Config) (le : Bool) :
    Flow.OrdinaryAccess.Dispatches machine (fire q le) (call q le) := by
  intro fn self args h v t
  rw [Flow.Linear.runs_iff,fire_effect]

end JsProof.Test262.TypedFromEditComposition
