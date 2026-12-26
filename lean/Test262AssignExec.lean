import Test262AssignRealm
import Test262PropertyHelper

/-! Script observations and transitions. Built-in valueOf and Symbol
toString are available only on the matching fresh wrapper with no own
shadow. Reading an object field in an assertion requires an own data
property. A caught assign exception resumes at the exact returned heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Assignments
open Objects Values

private def object (h : Realm) (name : String) : Option (ObjectId × Object) := do
  let .object id ← h.load name | none
  return (id,← h.node id)

private def isString : Key → Bool
  | .string _ => true
  | _ => false

def Observation.eval (h : Realm) : Observation → Option V
  | .variableRef name => h.load name
  | .access name key => do
    let (_,o) ← object h name
    let (k,_) ← key.eval h
    let some (.data v ..) := o.own k | none
    return v
  | .typeOf name => do
    let _ ← object h name
    return .primitive (.text (ascii "object"))
  | .valueOf name => do
    let (i,o) ← object h name
    guard (o.own (.string (ascii "valueOf"))).isNone
    h.boxed i
  | .toString name => do
    let (i,o) ← object h name
    guard (o.own (.string (ascii "toString"))).isNone
    let .symbol sym ← h.boxed i | none
    let description ← h.label sym
    return .primitive (.text (ascii "Symbol(" ++ description ++ [41]))
  | .ownNamesLength name => do
    let (_,o) ← object h name
    return .primitive (.number (Number.ofNat (o.ownKeys.filter isString).length))

private def accepted (h : Realm) : Use → Objects.Completion V → Option Realm
  | .throws true, .typeError => some h
  | .throws false, .throwValue (.object id) =>
    if h.extra.errors.contains id then some h else none
  | .declare name, .normal v =>
    if (Realm.load h name).isNone then some (Assignments.store h name v) else none
  | .store name, .normal v =>
    if (Realm.load h name).isSome then some (Assignments.store h name v) else none
  | .ignore, .normal _ => some h
  | _, _ => none

def Use.consume (out : Assign.Trace Locals V) (usage : Use) : Option Realm :=
  if out.heap.extra.invalid then none else accepted out.heap usage out.result

theorem Use.caught {kind : Bool} {out : Assign.Trace Locals V} {h : Realm}
    (ok : (Use.throws kind).consume out = some h) : out.heap = h ∧
      ((kind = true ∧ out.result = .typeError) ∨
       (kind = false ∧ ∃ id, out.result = .throwValue (.object id) ∧
         h.extra.errors.contains id = true)) := by
  obtain ⟨result,after,events⟩ := out
  cases valid : after.extra.invalid with
  | true => simp only [consume,valid,ite_true] at ok; cases ok
  | false =>
    simp only [consume,valid,Bool.false_eq_true,ite_false] at ok
    cases kind with
    | true =>
      cases result with
      | typeError => cases ok; exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
      | _ => cases ok
    | false =>
      cases result with
      | throwValue v =>
        cases v with
        | object id =>
          rw [accepted] at ok
          cases marked : after.extra.errors.contains id with
          | false =>
            simp only [marked,Bool.false_eq_true,ite_false] at ok
            cases ok
          | true =>
            simp only [marked,ite_true] at ok
            cases ok
            exact ⟨rfl,.inr ⟨rfl,id,rfl,marked⟩⟩
        | _ => cases ok
      | _ => cases ok

def expected (h : Realm) : Atom → Option V
  | .constant v => some (.primitive v)
  | .named name => h.load name
  | .symbol _ => none

def simple (compare : Bool) (h : Realm) : Statement → Option Realm
  | .declare id input => do
    guard (h.load id).isNone
    let (v,h') ← input.eval h
    return store h' id v
  | .effect input => (input.eval h).map Prod.snd
  | .same observed value => do
    let actual ← observed.eval h
    let want ← expected h value
    guard (Properties.same actual want)
    return h
  | .absent id key => do
    let (_,o) ← object h id
    guard (o.own (.string key)).isNone
    return h
  | .startLog => do
    guard (compare && h.extra.log.isNone)
    return {h with extra := {h.extra with log := some []}}
  | .compare wanted => do
    guard (compare && decide (h.extra.log = some wanted))
    return h
  | .invoke .. => none

def step (compare : Bool) (h : Realm) : Statement → Option Realm
  | .invoke a usage => do
    let (target,sources,ready) ← a.prepare h
    let out ← Assign.run methods ready target sources
    usage.consume out
  | s => simple compare h s

def Invoked (h : Realm) (a : Assignment) (usage : Use) (after : Realm) : Prop :=
  ∃ target sources ready out, a.prepare h = some (target,sources,ready) ∧
    Assign.Assigns methods ready target sources out ∧ usage.consume out = some after

theorem invoke_iff (compare : Bool) (h : Realm) (a : Assignment) (usage : Use) (after : Realm) :
    step compare h (.invoke a usage) = some after ↔ Invoked h a usage after := by
  rw [step]
  cases hit : a.prepare h with
  | none =>
    refine ⟨fun bad => (by cases bad),?_⟩
    rintro ⟨_,_,_,_,ok,_⟩
    rw [hit] at ok
    cases ok
  | some prepared =>
    obtain ⟨target,sources,ready⟩ := prepared
    change ((Assign.run methods ready target sources).bind (fun t => usage.consume t) = _) ↔ _
    rw [Assign.bind_some_iff]
    constructor
    · rintro ⟨out,ran,ok⟩
      exact ⟨_,_,_,_,hit,Assign.assigns_iff.mp ran,ok⟩
    · rintro ⟨_,_,_,out,yes,ran,ok⟩
      cases Option.some.inj (hit.symm.trans yes)
      exact ⟨_,Assign.assigns_iff.mpr ran,ok⟩

theorem Invoked.caught {h after : Realm} {a : Assignment} {kind : Bool}
    (exec : Invoked h a (.throws kind) after) :
    ∃ target sources ready out, a.prepare h = some (target,sources,ready) ∧
      Assign.Assigns methods ready target sources out ∧
      Assign.Replay methods ready out.events after ∧ out.heap = after ∧
      ((kind = true ∧ out.result = .typeError) ∨
       (kind = false ∧ ∃ id, out.result = .throwValue (.object id) ∧
         after.extra.errors.contains id = true)) := by
  obtain ⟨_,_,_,out,built,steps,ok⟩ := exec
  obtain ⟨final,thrown⟩ := Use.caught ok
  exact ⟨_,_,_,out,built,steps,final ▸ steps.replay,final,thrown⟩

end JsProof.Test262.Assignments
