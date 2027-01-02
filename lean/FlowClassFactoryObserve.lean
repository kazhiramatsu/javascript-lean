import FlowClassFactoryCatch

/-! Only a thrown string can open the catch scope. The scope is entered on the actual exit heap, and its binding is removed before control returns. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine fetch insist expectTrue Confirms)
open StringScripts (World State codec)
open StringScripts.StringFlow (V OutcomeCode)
open StringCalls (lastMethod)
open StringAbrupt (site)

def inspect (p : Program) (e : Expected) (out : Strings.Trace State) :
    Flow.Linear.Code World Unit :=
  match e,out.result with
  | .normal test,.normal d => normal p.method test d out.events
  | .caught g,.throwValue (.primitive (.text s)) =>
      StringAbrupt.AbruptFlow.caught (catchScope p g) s
  | _,_ => .blocked "unexpected string completion"

theorem inspect_iff {p : Program} {e f h plan out t} (ran : Strings.Executes f.ops h plan out) :
    Runs machine (inspect p e out) out.heap () t ↔
    Observed p.method f h plan e out ∧ t = out.heap := by
  constructor
  · intro seen
    obtain ⟨res,z,events⟩ := out
    cases e with
    | normal test =>
      cases res with
      | normal d =>
        obtain ⟨yes,room,eq⟩ := normal_iff.mp seen
        exact ⟨.normal yes room,eq⟩
      | _ => cases seen
    | caught g =>
      cases res with
      | throwValue v =>
        cases v with
        | primitive d =>
          cases d with
          | text s =>
            obtain ⟨hit,eq⟩ := StringAbrupt.AbruptFlow.caught_iff.mp seen
            exact ⟨.caught hit (ran.threw rfl).ignore,eq⟩
          | _ => cases seen
        | _ => cases seen
      | _ => cases seen
  rintro ⟨ok,rfl⟩
  cases ok with
  | normal yes room => exact normal_iff.mpr ⟨yes,room,rfl⟩
  | caught hit _ => exact StringAbrupt.AbruptFlow.caught_iff.mpr ⟨hit,rfl⟩

end JsProof.Test262.StringFactory.FactoryFlow
