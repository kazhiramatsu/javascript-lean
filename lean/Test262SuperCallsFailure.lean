import Test262SuperCallsEntry

/-!
Record where a super call stops. An invalid superclass still evaluates
its arguments. Rebinding must run Construct twice and leave the original
this binding in place. An ignored outer ReferenceError is kept separate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperErrors (Expected)
open JsProof.Test262.Runtime (Lexeme)

def Failure.stage : Failure → SuperCall.Stage
  | .argument => .arguments
  | .construction => .construct
  | .invalid => .invalid
  | .duplicate => .bindThis

def Failure.tries : Failure → Option Entry
  | .argument => do
    let (err,h) ← SuperErrors.fresh SuperErrors.initial SuperErrors.testCtor
    let (fn,t) := ObjectBox.generated h .undef
    let (child,u) := declare t (some Delete.objectLayout)
    return {heap := u, thrown := some err, plan := {
      child, parent := Delete.objectLayout.ctor, target := child.ctor,
      args := .thrower fn err, body := .empty }}
  | .construction => do
    let (err,h) ← SuperErrors.fresh SuperErrors.initial SuperErrors.testCtor
    return {derived h (.given []) (.raise err) with thrown := some err}
  | .invalid => do
    let (parse,h) := SuperErrors.initial.allocate (ObjectBox.functionObject 2)
    let h := put h "evaluatedArg" (flag false)
    let (child,u) := declare h (some Delete.objectLayout)
    let (.normal _,w) ← Prototypes.objectSet Proxies.inert u (.object child.ctor) (.object parse) | none
    return {heap := w, plan := {
      child, parent := Delete.objectLayout.ctor, target := child.ctor,
      args := .mark, body := .empty, parse := some parse }}
  | .duplicate => some (derived SuperErrors.initial (.given []) .empty)

def Failure.start (f : Failure) (e : Entry) : Option World :=
  match f with
  | .duplicate => e.run.map Prod.snd
  | _ => some e.heap

def Failure.Begins (f : Failure) (e : Entry) (w : World) :=
  match f with
  | .duplicate => ∃ self, e.Constructed self w
  | _ => w = e.heap

theorem start_iff {f : Failure} {e : Entry} {w : World} :
    f.start e = some w ↔ f.Begins e w := by
  cases f with
  | duplicate =>
    constructor
    · intro ok
      obtain ⟨⟨self,_⟩,first,rfl⟩ := Assign.map_some ok
      exact ⟨self,constructed_iff.mp first⟩
    · rintro ⟨self,first⟩
      rw [Failure.start,constructed_iff.mpr first];rfl
  | _ =>
    exact ⟨fun ok => (Option.some.inj ok).symm,fun eq => congrArg some (Eq.symm eq)⟩

def Why.caught (h : World) : Why → Option (V × World)
  | .reference => some (CompoundEnv.referenceError h)
  | .type => SuperErrors.catchError h .typeError
  | .raised err => some (err,h)
  | .unsupported => none

def Failure.endBody (h : World) : Failure → Option World
  | .duplicate => do
    let (.normal (.object _),w) ← SuperErrors.finishDerived h | none
    return w
  | .argument | .construction | .invalid => do
    let (.throwValue outer,w) ← SuperErrors.finishDerived h | none
    guard (CompoundEnv.referenceMatch w outer)
    return w

def Failure.Ended (h w : World) : Failure → Prop
  | .duplicate => ∃ self, SuperErrors.finishDerived h = some (.normal (.object self),w)
  | _ => ∃ outer, SuperErrors.finishDerived h = some (.throwValue outer,w) ∧
    CompoundEnv.referenceMatch w outer = true

theorem ended_iff {f : Failure} {h w : World} : f.endBody h = some w ↔ f.Ended h w := by
  cases f with
  | duplicate =>
    constructor
    · intro ok
      rw [Failure.endBody] at ok
      obtain ⟨⟨tag,_⟩,done,out⟩ := unpack ok
      cases tag with
      | normal v => cases v <;> cases out; exact ⟨_,done⟩
      | _ => cases out
    · rintro ⟨_,done⟩
      rw [Failure.endBody,done];rfl
  | _ =>
    constructor
    · intro ok
      rw [Failure.endBody] at ok
      obtain ⟨⟨tag,_⟩,done,out⟩ := unpack ok
      cases tag <;> try cases out
      obtain ⟨_,check,last⟩ := unpack out
      cases last
      exact ⟨_,done,guarded check⟩
    · rintro ⟨_,done,check⟩
      rw [Failure.endBody,done]
      dsimp only [Bind.bind,Option.bind]
      rw [check];rfl

def Failure.effect (w : World) : Failure → Bool
  | .invalid => decide (ObjectBox.lookup w "evaluatedArg" = some (flag true))
  | _ => true

def Failure.test (site : Failure) (want : Expected) : Option World := do
  let e ← site.tries
  let h ← site.start e
  let (.stopped atStage why,t) := e.plan.run h | none
  guard (decide (atStage = site.stage))
  let (err,u) ← why.caught t
  let w ← site.endBody (put u "caught" err)
  guard (site.effect w)
  let actual ← ObjectBox.lookup w "caught"
  guard (want.agrees w actual e.thrown)
  return w

def Failure.Passed (site : Failure) (want : Expected) (w : World) :=
  ∃ e h why t err u actual, site.tries = some e ∧ site.Begins e h ∧
    e.plan.Executes h (.stopped site.stage why,t) ∧ why.caught t = some (err,u) ∧
    site.Ended (put u "caught" err) w ∧ site.effect w = true ∧
    ObjectBox.lookup w "caught" = some actual ∧ want.agrees w actual e.thrown = true

theorem failed_iff {site : Failure} {want : Expected} {w : World} :
    site.test want = some w ↔ site.Passed want w := by
  constructor
  · intro ok
    unfold Failure.test at ok
    obtain ⟨e,tries,ok⟩ := unpack ok
    obtain ⟨h,start,ok⟩ := unpack ok
    cases hit : e.plan.run h with
    | mk status t =>
      rw [hit] at ok
      cases status <;> try cases ok
      obtain ⟨_,stage,ok⟩ := unpack ok
      obtain ⟨⟨err,u⟩,materialized,ok⟩ := unpack ok
      obtain ⟨last,ended,ok⟩ := unpack ok
      obtain ⟨_,effect,ok⟩ := unpack ok
      obtain ⟨actual,stored,ok⟩ := unpack ok
      obtain ⟨_,compared,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded stage)] at hit
      exact ⟨e,h,_,t,err,u,actual,tries,start_iff.mp start,executes_iff.mp hit,
        materialized,ended_iff.mp ended,guarded effect,stored,guarded compared⟩
  · rintro ⟨e,h,why,t,err,u,actual,tries,start,ran,materialized,ended,effect,stored,compared⟩
    rw [Failure.test,tries]
    dsimp only [Bind.bind,Option.bind]
    rw [start_iff.mpr start]
    dsimp only
    rw [executes_iff.mpr ran]
    dsimp only
    rw [decide_eq_true (Eq.refl site.stage),materialized]
    dsimp only [guard,ite_true]
    rw [ended_iff.mpr ended]
    dsimp only
    rw [effect,stored]
    dsimp only
    rw [compared];rfl
end JsProof.Test262.SuperCalls
