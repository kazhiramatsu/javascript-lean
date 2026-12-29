import Test262TemporalBoundaryInput

/-!
Certificate for the two nested for-of loops in the calendar month
boundary scripts. This fragment assumes built-in operations, ordinary
input bags, bounded calendar data, a fixed UTC offset where needed
and unmodified intrinsics. It checks both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

open TemporalBuiltin (Target listed)

def target (p : Params) (sub : Bool) : Target :=
  .method p.kind.family.name true (Parser.method sub)

theorem method (p : Params) (sub : Bool) : (target p sub).Listed := by
  apply listed
  obtain ⟨_,k⟩ := p
  cases k <;> cases sub <;> rfl

structure Verified (strict : Bool) (pr : Program) : Prop where
  constructor : (Target.ctor "Duration").Listed
  negate : (Target.method "Duration" true "negated").Listed
  factory : pr.params.factory.Listed
  method : (target pr.params pr.sub).Listed
  count : "daysInMonth" ∈ TemporalAPI.getters pr.params.kind.family.name
  day : "day" ∈ TemporalAPI.getters pr.params.kind.family.name
  possible : Live Example.realm pr.params (Example.world pr.params) ∧
    Dense.Methods Example.realm (Example.world pr.params)
  inputs : Checked pr
  run : ∀ (S : Type) (r : Host) (w : World S) (store : Calendars),
    Live r pr.params w → Dense.Methods r w → ∃ g u a, Execution strict r pr w store g u a

theorem verified {pr : Program} (ok : ready pr) (strict : Bool) : Verified strict pr := by
  have valid := checked ok
  obtain ⟨count,day⟩ := TemporalEnd.getters valid.kind
  exact ⟨listed rfl,listed rfl,listed (TemporalMerge.known pr.params.kind).1,method _ _,count,day,
    ⟨Example.live _,Dense.exampleMethods _⟩,valid,
    fun _ _ _ store live methods => execution strict live methods store valid⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts pr, LexedWith lexAll strict effective ts ∧ parse ts = some pr ∧ Verified strict pr

theorem pass {src header body : String} {ts : Tokens} {pr : Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some pr)
    (ok : ready pr = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,pr,lexedWith _ raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalBoundary
