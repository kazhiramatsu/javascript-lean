import Test262TemporalOptions
import FlowTemporalInvalidThrow

/-!
Get observes the bag's own property or its prototype. A validation
step has no further Get. Only an out-of-range decision halts the plan
with a successful error witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptionsComposition
open Objects Objects.Temporal TemporalOptions
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Flow (Runs)
variable {S : Type} {w t u v : World S} {r : TemporalInvalid.Realm} {strict : Bool}
  {p : TemporalOptions.Program} {sys : Machine S} {i j a : ObjectId} {x : Text}
  {k : Options.Kind} {lookup : Options.Lookup} {s err : Options.Step}
  {order : List Options.Step} {keys : List Options.Field}

def access (a : ObjectId) (lookup : Options.Lookup) : Options.Step → Code S Unit
  | .get field => TemporalWorld.checkAt 2 a (fieldKey field) (optionValue (lookup field))
  | .validate .. => .done ()

theorem access_iff : Runs sys (access a lookup s) w () t ↔ Access w a lookup s ∧ w = t := by
  cases s with
  | get => exact TemporalWorld.checkAt_iff
  | validate =>
    exact ⟨(fun ran => by cases ran; exact ⟨trivial,rfl⟩),fun ⟨_,h⟩ => by cases h; exact .done⟩

abbrev Failure := Options.Step × List Options.Field

def advance (k : Options.Kind) (lookup : Options.Lookup)
    (s : Options.Step) (rest : Code S Failure) : Code S Failure :=
  match s.check k lookup with
  | .outOfRange => .done (s,logRead s [])
  | .unknown => .blocked "option validation outside the admitted fragment"
  | .next => rest.bind fun pair => .done (pair.1,logRead s pair.2)

def scan (a : ObjectId) (k : Options.Kind) (lookup : Options.Lookup) :
    List Options.Step → Code S Failure
  | [] => .blocked "all options passed"
  | s::more => seq (access a lookup s) (advance k lookup s (scan a k lookup more))

theorem scan_sound (run : Runs sys (scan a k lookup order) w (err,keys) t) :
    ReadTo w a k lookup order err keys ∧ w = t := by
  induction order generalizing err keys with
  | nil => cases run
  | cons step rest ih =>
    obtain ⟨_,first,last⟩ := seq_iff.mp run
    obtain ⟨got,rfl⟩ := access_iff.mp first
    rw [advance] at last
    cases h : step.check k lookup with
    | unknown => rw [h] at last; cases last
    | outOfRange => rw [h] at last; cases last; exact ⟨.error got h,rfl⟩
    | next =>
      rw [h,Runs.bind_iff] at last
      obtain ⟨⟨_,_⟩,_,tail,done⟩ := last
      cases done
      obtain ⟨ran,eq⟩ := ih tail
      exact ⟨.next got h ran,eq⟩

theorem scan_complete (h : ReadTo w a k lookup order err keys) :
    Runs sys (scan a k lookup order) w (err,keys) w := by
  induction h with
  | error got hit =>
    refine seq_iff.mpr ⟨_,access_iff.mpr ⟨got,rfl⟩,?_⟩
    rw [advance,hit]
    exact .done
  | next got ok _ ih =>
    refine seq_iff.mpr ⟨_,access_iff.mpr ⟨got,rfl⟩,?_⟩
    rw [advance,ok]
    exact Runs.bind ih .done

theorem scan_iff : Runs sys (scan a k lookup order) w (err,keys) t ↔
    ReadTo w a k lookup order err keys ∧ w = t :=
  ⟨scan_sound,fun ⟨h,eq⟩ => by cases eq; exact scan_complete h⟩

end JsProof.Test262.TemporalOptionsComposition
