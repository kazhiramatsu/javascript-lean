import FlowClassRegExpLineRoute

/-! The host gate remains a parameter. Every permitting policy has the
    identical throw and final heap. A denying policy cannot pass. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLine.EvalFlow
open Objects
open PrimitiveHome (key)
open RegExpIterator (functionPrototype)
open RegExpInvalid (syntaxCtor syntaxPrototype syntaxName syntaxPath)
open RegExpMatch.AccessFlow (path path_effect check_effect checked resolves)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V allocate)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open Values (Text)

open Objects.RegExpLine (permission classify classify_iff)

def program (allow : Text → Bool) (p : Program) : Code Unit :=
  (prepare p.route).bind fun _ =>
    (expectTrue (Strings.allowed p.input)).bind fun _ =>
      (Flow.RegExpLine.execute allow p.input syntaxPrototype).bind (observe p.route)

def Trace (allow : Text → Bool) (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program allow p) initial) (Flow.VM.start (.done ()) t)

theorem trace_iff {allow p t} :
    Trace allow p t ↔ allow p.input = true ∧ check p = true ∧ (error p.route).2 = t := by
  rw [Trace,Flow.Linear.trace_iff,program,sequence,prepare_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [(Confirms.test ..).thenDo,check]
  cases valid : Strings.allowed p.input with
  | false => exact ⟨fun no => (by cases no),fun no => (by cases no.2.1)⟩
  | true =>
    rw [ite_eq_left rfl,sequence,Flow.RegExpLine.execute_effect,
      Objects.RegExpLine.evaluate,permission]
    cases allow p.input
    · exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
    rw [ite_eq_left rfl]
    cases classify p.input with
    | none => exact ⟨fun no => (by cases no),fun no => (by cases no.2.1)⟩
    | some pair =>
      cases pair
      change effect (observe p.route (.throwValue (.object (error p.route).1)))
        (error p.route).2 = some ((),t) ↔ true = true ∧ caught p.route = true ∧ _
      rw [observe_effect]
      cases caught p.route
      · exact ⟨fun no => (by cases no),fun no => (by cases no.2.1)⟩
      constructor
      · intro eq; cases eq; exact ⟨rfl,rfl,rfl⟩
      rintro ⟨_,_,rfl⟩
      rfl

theorem verified_iff {p} : check p = true ↔ Verified p := by
  refine ⟨verified,fun ok => ?_⟩
  obtain ⟨m,c,reason⟩ := ok.invalid
  have handler : caught p.route = true := by
    have h := ok.checked
    cases eq : p.route with
    | throws => rfl
    | catches b => rw [eq] at h; exact h.2.2
  rw [check,Strings.allowed_iff.mpr ok.valid,classify_iff.mpr reason,handler]
  rfl

def Complete (p : Program) :=
  ∀ allow : Text → Bool, allow p.input = true → Trace allow p (error p.route).2

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ok => verified (trace_iff.mp (ok (fun _ => true) rfl)).2.1,
    fun ok _ permitted => trace_iff.mpr ⟨permitted,verified_iff.mpr ok,rfl⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpLine.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpLine.EvalFlow
