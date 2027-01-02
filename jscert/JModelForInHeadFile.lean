import JModelForInHeadSetter

/-!
The empty-object case performs no assignment. A null head instead
executes the statement following the semicolon when present. Retain the
separate mode guard and the trailing value observed by the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInHeadFile
open Test262 Test262.ForInHead
open ForOf.Lexical (Atom Answer Memory globals EmptyResult emptyLoop)
open ForInHeadSource (subject)
open IsolatedRead
open AsyncMachine (Ends)

def after (trailing : Option Atom) : Job EmptyResult :=
  let h : Memory := {outside := .initialized .undef}
  let ctx := match trailing with
    | none => h
    | some v => h.outerWrite v
  (demand (ForOf.Lexical.load ctx globals)).bind fun value =>
    .done ⟨0,value,trailing.getD .undef⟩

theorem after_eq (trailing : Option Atom) : extract (after trailing) = emptyLoop trailing := by
  cases trailing <;> rfl

def action : ForInHead.Action → Job (List Answer)
  | .count lhs src => ForInHeadSource.count lhs src
  | .capture => ForInHeadSource.capture
  | .setter => ForInHeadSetter.answers

theorem action_eq (a : ForInHead.Action) : extract (action a) = observe a := by
  cases a with
  | count lhs src => exact ForInHeadSource.count_eq lhs src
  | capture => exact ForInHeadSource.capture_eq
  | setter => exact ForInHeadSetter.answers_eq

def Evidence : ForInHead.Program → Prop
  | .compare a expected => Ends (action a) () expected ()
  | .skipped => Ends (subject .empty) () (.keys []) ()
  | .asi trailing => Ends (subject .null) () .stop () ∧
      Ends (after trailing) () ⟨0,.normal (trailing.getD .undef),trailing.getD .undef⟩ ()

theorem observed {p : ForInHead.Program} : Evidence p ↔ Observed p := by
  constructor
  · cases p with
    | compare => rw [Evidence,trace,action_eq]; exact Observed.compare
    | skipped => rw [Evidence,trace,ForInHeadSource.source_eq]; exact Observed.skipped
    | asi =>
      rw [Evidence,trace,ForInHeadSource.source_eq,trace,after_eq]
      exact fun h => .asi h.1 h.2
  · intro ok
    cases ok with
    | compare h => rw [Evidence,trace,action_eq]; exact h
    | skipped h => rw [Evidence,trace,ForInHeadSource.source_eq]; exact h
    | asi h a =>
      rw [Evidence,trace,ForInHeadSource.source_eq,trace,after_eq]
      exact ⟨h,a⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {mode : ForInHead.Mode} {strict : Bool} {src : String} :
    ForInHead.Pass mode strict src ↔
      allowed mode strict = true ∧
      Accepted sys s AsyncFromSync.lexAll (ForInHead.read mode) strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,observed.mpr d⟩,
    fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,observed.mp d⟩⟩

end JsProof.JSCert.Registered.ForInHeadFile
