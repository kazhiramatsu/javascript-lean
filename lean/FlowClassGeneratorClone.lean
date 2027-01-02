import FlowClassGeneratorConstruct

/-! The returned capture keeps the pattern and subject, the private
    matcher, and the mode derived from the observed flag string. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIterator.CloneFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode)
open StringFlags (Realm Scope)
open StringMatchIterator (ctor species)
open StringFlags.FlagFlow (handler handles methods methods_models)
open RegExpCoercion.CoerceFlow (native native_iff)
open PrimitiveHome (key)
variable {r : Realm} {g : Bool} {i : ObjectId} {s : Text}

def capture (p : Pattern) (s : Text) (g : Bool) : Plan Capture :=
  (allocate (flags g)).bind fun i =>
  (identify i s g).bind fun _ =>
  (construct i g).bind fun j => .read fun r =>
  .done ⟨j,r,p,s,(flags g).contains 103,(flags g).contains 117 || (flags g).contains 118⟩

theorem captured {p c} (ok : Cloned p s g c) (eq : c.subject = s) :
    Runs machine (capture p s g) initial c c.realm := by
  have finish : Capture.mk c.id c.realm p s ((flags g).contains 103)
      ((flags g).contains 117 || (flags g).contains 118) = c := by
    rw [ok.global,ok.unicode,← ok.pattern,← eq]
  exact .bind (allocated ok.literal) (.bind (identified ok eq)
    (.bind (constructed ok) (.read (finish ▸ Runs.done))))

theorem valid {p} (ok : Cloned p s g (clone p s g)) : Strings.allowed s = true :=
  Strings.allowed_iff.mpr (Strings.representable
    (ops := (StringFlags.ops (original g).2.scope).strings)
    (v := .primitive (.text s)) (Strings.coerce_iff.mpr ok.subject))

def checked (p : Pattern) (s : Text) (g : Bool) : Plan Capture :=
  (expectTrue (Strings.allowed s)).bind fun _ => capture p s g

theorem checked_iff {p c t} :
    Runs machine (checked p s g) initial c t ↔
      Cloned p s g (clone p s g) ∧ c = clone p s g ∧ t = c.realm := by
  constructor
  · intro hit
    obtain ⟨_,_,test,_⟩ := Runs.bind_iff.mp hit
    have admitted := ((Confirms.test ..).run.mp test).1
    have ok := cloned p (Strings.allowed_iff.mp admitted) g
    have same := Option.some.inj ((Flow.Linear.runs_iff.mp hit).symm.trans
      (Flow.Linear.runs_iff.mp (.bind ((Confirms.test ..).run.mpr ⟨admitted,rfl⟩)
        (captured ok rfl))))
    exact ⟨ok,congrArg Prod.fst same,(congrArg Prod.snd same).trans
      (congrArg Capture.realm (congrArg Prod.fst same)).symm⟩
  rintro ⟨ok,rfl,rfl⟩
  exact .bind ((Confirms.test ..).run.mpr ⟨valid ok,rfl⟩) (captured ok rfl)

end JsProof.Test262.RegExpIterator.CloneFlow
