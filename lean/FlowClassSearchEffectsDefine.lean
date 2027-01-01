import FlowClassSearchEffectsUpdate

/-! Defining a new getter can shadow an inherited getter without calling
    it. Preserve the other accessor of a configurable own property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchEffects.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset)
open Flow.Linear.Gate (allow found)

def member (old : Option Descriptor) (config : Option Bool) (entry : Member) : Code Descriptor :=
  let c := config.getD (old.any Descriptor.configurable)
  let e := old.any Descriptor.enumerable
  match entry with
  | .getter body => (close body).bind fun id =>
      .done (.accessor (some id) (previousSetter old) e c)
  | .setter => (close (.simple ⟨[],.normal (.scalar (.constant .undef))⟩)).bind fun id =>
      .done (.accessor (previousGetter old) (some id) e c)
  | .data a => (term a).bind fun v => .done (.data v (previousWritable old) e c)

theorem member_effect (old config entry h) :
    effect (member old config entry) h = Member.eval h old config entry := by
  cases entry with
  | getter | setter => rfl
  | data a =>
    unfold member Member.eval
    apply receiving (term_effect a h)
    intros
    rfl

def setSlot (i : ObjectId) (o : Object) (k : Key) (d : Descriptor) : Code Unit :=
  .read fun h =>
  let put := fun next => Flow.Plan.write (W := Realm) (Q := Empty) (R := Empty)
    (h.setNode i next) (.done ())
  if !ArrayScripts.isArray (project h) i then put (o.put k d)
  else insist (decide (k ≠ Assign.lengthKey)) <|
    fetch (Arrays.lengthOf o) fun (n,w) => fetch (Arrays.defineSlot o n w k d) put

theorem slot_effect (i o k d h) :
    effect (setSlot i o k d) h =
      (do let after ← updated o k d (ArrayScripts.isArray (project h) i)
          return h.setNode i after).map receipt := by
  rw [setSlot,effect,updated]
  cases ArrayScripts.isArray (project h) i with
  | false => rfl
  | true =>
    by_cases length : k ≠ Assign.lengthKey
    · unfold guard
      rw [decide_eq_true length,ite_eq_left length]
      cases Arrays.lengthOf o with
      | none => rfl
      | some pair =>
        obtain ⟨n,w⟩ := pair
        dsimp only [Option.bind_eq_bind,Option.bind_some,fetch,insist,ite_true]
        cases Arrays.defineSlot o n w k d <;> rfl
    · unfold guard
      rw [decide_eq_false length,ite_eq_right length]
      rfl

def install (d : Definition) : Code Unit :=
  (term d.base).bind fun
  | .object i => .read fun t => fetch (t.node i) fun o =>
      let old := o.own d.key
      insist ((old.map Descriptor.configurable).getD o.extensible) <|
      (member old d.configurable d.member).bind (setSlot i o d.key)
  | _ => .blocked "invalid property base"

theorem install_effect (d h) : effect (install d) h = (define h d).map receipt := by
  rw [install,define]
  apply Flow.Linear.Gate.value (term_effect d.base h)
  intro v t
  cases v with
  | object i =>
    rw [effect]
    apply found
    intro o
    apply allow
    intro _
    apply Flow.Linear.Gate.value (member_effect (o.own d.key) d.configurable d.member t)
    intro desc next
    exact slot_effect i o d.key desc next
  | _ => rfl

end JsProof.Test262.SearchEffects.HookFlow
