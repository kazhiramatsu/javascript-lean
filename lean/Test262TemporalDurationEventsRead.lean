import Test262TemporalFieldEvents
import Test262TemporalTextRead

/-!
The from and with calls on Duration have no options object. All ten
fields must be present so an update cannot retain any previous component.
Check the read order independently of the helper's constructor order.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalBagEvents (component present operand usable durationReads DurationInput)
open TemporalFieldEvents (Instance Handlers Available Setup prepare begins Start Fresh)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

structure Program where
  arg : Option Input
  fields : Bag
  expected : Events
  answer : List Literal
  deriving Repr, Lean.ToExpr

def Program.receiver (p : Program) := p.arg.map fun i => Instance.mk i []

def Program.site (p : Program) : Site :=
  ⟨.duration,if p.arg.isSome then .withFields else .fromString⟩

open TemporalBagEvents.Read (array binding empty bag instanceDecl compare)

def parse (ts : Tokens) : Option Program := do
  let start := instanceDecl ts
  let (xs,t) ← array "expected" ((start.map Prod.snd).getD ts)
  let (b,t) ← bag "fields" (← empty t)
  let t ← binding "result" t
  let t ← if start.isSome then TemporalFieldEvents.Read.startWith t
    else TemporalFieldEvents.Read.method "Duration" t
  let t ← take [.word "fields",.rp,.semi,.word "TemporalHelpers",.dot,.word "assertDuration",
    .lp,.word "result"] t
  let (ys,t) ← TemporalText.Read.many 10 t
  let [] ← compare "expected" (← endTest t) | none
  return ⟨start.map Prod.fst,b,xs,ys⟩

def check (p : Program) :=
  p.site.target.admitted && begins .duration p.receiver &&
  usable p.fields false && (results p.fields durationReads).all present &&
  checkLog (events p.fields durationReads) p.expected &&
  TemporalHelpers.check (.duration (operand p.fields)) .duration p.answer

structure Evaluation (p : Program) : Prop where
  listed : p.site.target.Listed
  start : Start .duration p.receiver
  input : DurationInput p.fields false (operand p.fields) p.expected
  all : ∀ x, x ∈ results p.fields durationReads → present x = true
  matchesResult : TemporalHelpers.Matches (.duration (operand p.fields)) .duration p.answer

theorem complete {xs : List Scalar} (ok : xs.all present = true) :
    ∀ x, x ∈ xs → present x = true := by
  induction xs with
  | nil => intro x impossible; cases impossible
  | cons y ys ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro x mem
    cases mem with
    | head => exact ok.1
    | tail _ later => exact ih ok.2 x later

theorem evaluated {p} (ok : check p = true) : Evaluation p := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨listed,good⟩,use⟩,full⟩,log⟩,answer⟩ := ok
  have d := TemporalBagEvents.inputChecked use
  rw [log_eq log] at d
  exact ⟨TemporalBuiltin.listed listed,TemporalFieldEvents.started good,d,complete full,
    TemporalHelpers.matches_check answer⟩

end JsProof.Test262.TemporalDurationEvents
