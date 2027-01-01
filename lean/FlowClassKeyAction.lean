import FlowClassKeyConvert

/-! After conversion the home object's live prototype is the second
    base. Get and Set still begin at the captured first base. The VM
    uses the ordinary property dispatchers, generic numeric conversion
    and compound arithmetic for the two read-modify-write forms. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperKey.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open CompoundAccess (constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open ObjectBox.BoxFlow (load load_effect)

def get (s : Site) : Code V :=
  .read fun h =>
  (Flow.OrdinaryAccess.get (setter s) s.first.id (key "p") (.object s.home)
    h.nodes.length).bind fun
    | .normal v => .done v
    | _ => .blocked "abrupt super read"

theorem get_effect (s h) : effect (get s) h = s.get h := by
  rw [get,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.get_iff (calls s) ..),Site.get]
  cases Objects.get s.ops.calls h s.first.id (key "p") (.object s.home) h.nodes.length with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def store (s : Site) (v : V) : Code V :=
  .read fun h =>
  (Flow.OrdinaryAccess.set (setter s) s.first.id (key "p") v (.object s.home)
    h.nodes.length).bind fun
    | .normal true => .done v
    | _ => .blocked "unsuccessful super write"

theorem store_effect (s v h) :
    effect (store s v) h = (s.set h v).map fun t => (v,t) := by
  rw [store,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.set_iff (calls s) ..),Site.set]
  cases Objects.set s.ops.calls h s.first.id (key "p") v (.object s.home) h.nodes.length with
  | none => rfl
  | some pair => rcases pair with ⟨(_|_)|_|_,_⟩ <;> rfl

def add (s : Site) (old rhs : V) : Code V :=
  (Flow.AssignExpr.calculate Compound.arithmetic .add old rhs).bind fun
    | .normal v => store s v
    | _ => .blocked "abrupt addition"

def increment (s : Site) (v : V) : Code V :=
  (Flow.AssignExpr.convert Compound.arithmetic .sub v).bind fun
    | .normal old => fetch (Objects.Update.adjust sum .inc old) (store s)
    | _ => .blocked "abrupt numeric conversion"

def action (s : Site) : Action → Code V
  | .get => get s
  | .put v => store s v
  | .add rhs => (get s).bind fun old => add s old rhs
  | .inc => (get s).bind (increment s)

theorem action_effect (s a h) : effect (action s a) h = a.execute s h := by
  cases a with
  | get => exact get_effect ..
  | put v =>
    rw [action,store_effect,Action.execute]
    cases s.set h v <;> rfl
  | add rhs =>
    rw [action,sequence,get_effect,Action.execute]
    cases s.get h with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [add,sequence,effect_of_implements Flow.AssignExpr.calculated,Compound.calculate]
      cases Objects.Compound.calculate Compound.arithmetic .add t v rhs with
      | none => rfl
      | some pair =>
        rcases pair with ⟨status,u⟩
        cases status with
        | normal result =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [store_effect]
          cases s.set u result <;> rfl
        | _ => rfl
  | inc =>
    rw [action,sequence,get_effect,Action.execute]
    cases s.get h with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [increment,sequence,effect_of_implements Flow.AssignExpr.converted]
      cases Objects.Compound.convert Compound.arithmetic .sub t v with
      | none => rfl
      | some pair =>
        rcases pair with ⟨status,u⟩
        cases status with
        | normal old =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases Objects.Update.adjust sum .inc old with
          | none => rfl
          | some result =>
            dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
            rw [store_effect]
            cases s.set u result <;> rfl
        | _ => rfl

theorem action_iff {s a h v w} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (action s a) h)
      (Flow.VM.start (.done v) w) ↔ Trace s h a v w := by
  rw [Flow.Linear.trace_iff,action_effect,executed_iff]

end JsProof.Test262.SuperKey.KeyFlow
