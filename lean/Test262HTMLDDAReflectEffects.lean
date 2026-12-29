import Test262HTMLDDAReflectProxy

/-! The trap's argument is separate from the caller's attributes.
Reads inside the pure observation trap commute with the subsequent
invariant check, which only consults the unchanged ordinary target. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V key)
open Properties (Fields)

def assigned (v result requested : V) : Option Replies := do
  let (r,h) ← via ⟨some v,result⟩ (realm plain (literal (valueField requested))) prop
  let x ← loadValue h target prop
  let (.normal true,u) ← Deletion.remove h target prop | none
  let present ← search u target prop u.nodes.length
  return [r,.scalar x,status true,status present.isSome]

def Effect (v answer requested : V) (rs : Replies) : Prop :=
  ∃ r h x u present,
    Via ⟨some v,answer⟩ (realm plain (literal (valueField requested))) prop r h ∧
    loadValue h target prop = some x ∧
    Deletion.Removed h target prop (.normal true,u) ∧
    search u target prop u.nodes.length = some present ∧
    rs = [r,.scalar x,status true,status present.isSome]

theorem effect {v answer requested rs} (ok : assigned v answer requested = some rs) :
    Effect v answer requested rs := by
  unfold assigned at ok
  obtain ⟨⟨r,h⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨x,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,u⟩,gone,rest⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | normal b =>
    cases b with
    | true =>
      obtain ⟨p,has,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨r,h,x,u,p,via_sound ran,read,Deletion.remove_iff.mp gone,has,rfl⟩
    | false => cases rest
  | _ => cases rest

def configKey := key "configurable"
def enumKey := key "enumerable"
def valueKey := key "value"
def writableKey := key "writable"

def input (cfg en value : V) :=
  realm plain (((row configKey cfg).put enumKey (.fresh en)).put valueKey (.fresh value))

def observe (h : World) (i : ObjectId) : Option Replies := do
  let c ← loadValue h i configKey
  let e ← loadValue h i enumKey
  let v ← loadValue h i valueKey
  let existsField ← search h i writableKey h.nodes.length
  return [status (decide (i ≠ attrs)),.scalar c,.scalar e,.scalar v,status existsField.isSome]

def viewed (cfg en value result : V) : Option Replies := do
  let (r,h) ← via ⟨none,result⟩ (input cfg en value) prop
  let event :: _ := h.extra | none
  let seen ← observe h event.descriptor
  return seen ++ [r]

def View (cfg en value result : V) (rs : Replies) : Prop :=
  ∃ r h event log seen, Via ⟨none,result⟩ (input cfg en value) prop r h ∧
    h.extra = event :: log ∧ observe h event.descriptor = some seen ∧ rs = seen ++ [r]

theorem view {cfg en value result rs} (ok : viewed cfg en value result = some rs) :
    View cfg en value result rs := by
  unfold viewed at ok
  obtain ⟨⟨r,h⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next event log eq =>
    obtain ⟨seen,obs,doneEq⟩ := Assign.bind_some_iff.mp rest
    cases doneEq
    exact ⟨r,h,event,log,seen,via_sound ran,eq,obs,rfl⟩
  · cases rest

theorem alias_free (cfg en value : V) (d : Fields) :
    let h := input cfg en value
    let t := stamp h prop d
    attrs ≠ h.nodes.length ∧ t.node h.nodes.length = some (literal d) :=
  ⟨by change 6 ≠ 11; decide,(stamped _ _ _).2.1⟩

end JsProof.Test262.HTMLDDAReflect
