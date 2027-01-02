import FlowObjectLocaleFile
import Test262ObjectLocaleReceivers

/-! Control observations use the same replacement and invocation
plans as source commands. They distinguish the strict and sloppy
bindings, including the extra function call in the getter case. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocaleComposition
open ObjectLocale
open Objects (ObjectId Object Key)
open GeneratorMeta (V key str flag)
open Flow.Linear (Code machine effect sequence require require_eq fetch lookup_eq continue_eq
  store store_trace store_iff)
open Flow.Effect (Implements)
variable {h t u : World} {v : V} {id : ObjectId} {args : List V}
  {strict helper locale : Bool} {source : Receiver} {p : ObjectLocale.Program}
open ObjectLocale (entered boundType)
open Flow.Linear (resume)

def trial (change : Patch) (b : Bool) : Code World (V × List (V × V)) :=
  (update change).bind fun _ =>
  (value (method true (.boolean b))).bind fun result => .read fun t =>
    .done (result,t.extra.events.reverse.filterMap (entered t))

theorem trial_eq (strict change b) :
    (effect (trial change b) (initial strict)).map Prod.fst = observe strict change b := by
  rw [trial,resume,update_eq,observe]
  cases patch (initial strict) change with
  | none => rfl
  | some s =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,value_eq,method_eq]
    cases methodCall s true (.boolean b) with
    | none => rfl
    | some pair => obtain ⟨r,t⟩ := pair; cases r <;> rfl

theorem trial_iff {change : Patch} {b : Bool} {obs : V × List (V × V)} :
    (∃ t, Exec (trial change b) (initial strict) obs t) ↔ observe strict change b = some obs := by
  rw [←trial_eq]
  constructor
  · rintro ⟨t,ran⟩
    rw [Flow.Linear.trace_iff.mp ran]
    rfl
  · cases eq : effect (trial change b) (initial strict) with
    | none => intro no; cases no
    | some pair =>
      obtain ⟨res,t⟩ := pair
      intro seen
      cases seen
      exact ⟨t,Flow.Linear.trace_iff.mpr eq⟩

theorem receives (strict b : Bool) :
    ∃ t, Exec (trial .method b) (initial strict)
      (boundType strict,[(flag b,boundType strict)]) t :=
  trial_iff.mpr (method_receives strict b)

theorem getter_receives_twice (strict b : Bool) (x : String) :
    ∃ t, Exec (trial (.getter x) b) (initial strict)
      (boundType strict,[(flag b,boundType strict),(flag b,boundType strict)]) t :=
  trial_iff.mpr (getter_receives strict b x)

theorem incompatible {x : String} {b : Bool} {obs : V × List (V × V)}
    (first : Exec (trial (.getter x) b) (initial true) obs h)
    (second : Exec (trial (.getter x) b) (initial false) obs t) : False :=
  distinct b x ((trial_iff.mp ⟨_,first⟩).trans (trial_iff.mp ⟨_,second⟩).symm)

theorem length_not_writable {s : Values.Text}
    (ran : Exec (command (.verify s)) h () t) :
    let (i,u) := closure h (.trial s)
    (∃ old, old ≠ .object i ∧ Properties.WriteProbe call u localeId lengthKey old
      (.object i) false u) ∧ t = record u (.checkedWritable i) :=
  (command_iff.mp ran).unwritable

theorem no_enumeration {x : String} (ran : Exec (command (.loop x)) h () t) :
    t = h ∧ ∀ k, ¬ Properties.Enumerates h localeId k :=
  (command_iff.mp ran).loop_empty

end JsProof.Test262.ObjectLocaleComposition
