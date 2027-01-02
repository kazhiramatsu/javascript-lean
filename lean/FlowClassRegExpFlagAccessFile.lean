import FlowClassRegExpFlagAccess

/-! Each allocation extends the same branded realm. Descriptor extraction
    and expected syntax errors preserve the caller's state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagAccess.AccessFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence isolate isolate_eq Cell insist expectTrue Confirms)
open StringFlags (Scope Realm Literal prototype origin create reading)
open StringFlags.FlagFlow (handler handles)
open StringScripts (World)
open StringScripts.StringFlow (V)
open RegExpFlags (Flag)
open RegexpFlagProperty (Site)
open RegexpFlagProperty.FlagFlow (capture capture_iff)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)

def command : Statement → Plan Unit
  | .direct rx f yes => direct rx f yes
  | .borrowed f x expected => borrowed f x expected
  | .rejected rx => rejection rx

theorem command_iff {r s t} (valid : Standard r) :
    Flow.Runs machine (command s) r () t ↔ Step r s t := by
  cases s with
  | direct rx f yes =>
    rw [command,direct_iff valid]
    constructor
    · rintro ⟨a,b,c,rfl⟩
      exact .direct a b c
    intro hit
    cases hit with
    | direct a b c => exact ⟨a,b,c,rfl⟩
  | borrowed f x expected =>
    rw [command,borrowed_iff]
    constructor
    · rintro ⟨a,b,c,rfl⟩
      exact .borrowed a b c
    intro hit
    cases hit with
    | borrowed a b c => exact ⟨a,b,c,rfl⟩
  | rejected rx =>
    rw [command,rejection_iff]
    constructor
    · rintro ⟨a,b,rfl⟩
      exact .syntaxError a b
    intro hit
    cases hit with
    | syntaxError a b => exact ⟨a,b,rfl⟩

theorem standard_step {r s t} (valid : Standard r) (ok : Step r s t) : Standard t := by
  cases ok with
  | direct => exact unchanged valid _
  | _ => exact valid

def Trace (r : Realm) (xs : Program) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command xs) r)
    (Flow.VM.start (.done ()) t)

theorem append {r xs ys t} :
    Trace r (xs ++ ys) t ↔ ∃ u, Trace r xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

theorem trace_iff {r xs t} (valid : Standard r) :
    Trace r xs t ↔ Runs r xs t ∧ Standard t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing r t with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl
      exact ⟨.done,valid⟩
    rintro ⟨ok,_⟩
    cases ok
    rfl
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨s,first,go⟩
      have step := (command_iff valid).mp first
      obtain ⟨last,safe⟩ := (ih (standard_step valid step)).mp go
      exact ⟨.next step last,safe⟩
    rintro ⟨hit,safe⟩
    cases hit with
    | next a b =>
      exact ⟨_,(command_iff valid).mpr a,(ih (standard_step valid a)).mpr ⟨b,safe⟩⟩

def Complete (p : Program) := p.isEmpty = false ∧ ∃ t, Trace StringFlags.initial p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨ok,t,hit⟩ => ⟨ok,t,(trace_iff standard).mp hit⟩,
   fun ⟨ok,t,hit⟩ => ⟨ok,t,(trace_iff standard).mpr hit⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringFlagsScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegexpFlagAccess.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegexpFlagAccess.AccessFlow
