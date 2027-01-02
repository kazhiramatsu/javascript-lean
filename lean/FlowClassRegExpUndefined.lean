import FlowClassRegExpAccess
import FlowClassStringOrderMethods
import Test262RegExpCoercion

/-! The relational meaning requires the global read to produce
    undefined. Its checker also inspects the descriptor flags.
    Constructors below use the read itself, without imposing the
    checker's extra flag condition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCoercion.CoerceFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text Datum)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate body body_effect fire fires basic basic_effect)
open StringSplitOrder (Methods)
open StringSplitOrder.OrderFlow (literal literal_iff source source_iff)

open RegExpUndefined (Form Evaluated emptyBody)
open Flow.OrdinaryAccess (get get_iff)

def binding (name : String) : Code Unit :=
  (get fire globalId (key name) (.object globalId) 1).bind fun out =>
    expectTrue (decide (out = .normal .undef))

theorem binding_iff {h t name} :
    Runs machine (binding name) h () t ↔
      Get StringScripts.getter h globalId (key name) (.object globalId) 1
        (.normal .undef,h) ∧ t = h := by
  rw [binding,Runs.bind_iff]
  constructor
  · rintro ⟨out,s,read,check⟩
    obtain ⟨eq,last⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true eq
    have seen := Objects.get_iff.mpr ((get_iff fires ..).mp read)
    have inert {receiver d} (r : Read StringScripts.getter h receiver d (.normal .undef,s)) :
        s = h := by cases r <;> rfl
    have same : s = h := by
      obtain ⟨_,_,found⟩ := seen
      exact inert found
    cases same
    exact ⟨seen,last⟩
  rintro ⟨found,rfl⟩
  exact ⟨_,_,(get_iff fires ..).mpr (Objects.get_iff.mp found),
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def undefinedPlan : Form → Code Unit
  | .omitted => .done ()
  | .voidZero => (.done (0 : Nat) : Code Nat).bind fun _ => .done ()
  | .empty => (body emptyBody).bind fun out => expectTrue (decide (out = .normal .undef))
  | .global => binding "undefined"
  | .hoisted name => binding name

theorem undefined_iff {h t x} :
    Runs machine (undefinedPlan x) h () t ↔ Evaluated h x .undef ∧ t = h := by
  constructor
  · intro hit
    cases x with
    | omitted => cases hit; exact ⟨.omitted,rfl⟩
    | voidZero =>
      obtain ⟨_,_,first,second⟩ := Runs.bind_iff.mp hit
      cases first; cases second; exact ⟨.voidZero,rfl⟩
    | empty =>
      obtain ⟨out,t,first,second⟩ := Runs.bind_iff.mp hit
      rw [Flow.Linear.runs_iff,body_effect] at first
      have fixed : StringScripts.invoke emptyBody h = some (.normal .undef,h) := rfl
      rw [fixed] at first
      cases first
      exact ⟨.empty fixed,((Confirms.test ..).run.mp second).2⟩
    | global =>
      obtain ⟨get,rfl⟩ := binding_iff.mp hit
      exact ⟨.global get,rfl⟩
    | hoisted =>
      obtain ⟨get,rfl⟩ := binding_iff.mp hit
      exact ⟨.declared get,rfl⟩
  rintro ⟨e,rfl⟩
  cases e with
  | omitted => exact .done
  | voidZero => exact .bind .done .done
  | global read => exact binding_iff.mpr ⟨read,rfl⟩
  | declared read => exact binding_iff.mpr ⟨read,rfl⟩
  | empty done =>
    refine .bind ?_ ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)
    rw [Flow.Linear.runs_iff,body_effect,done]

end JsProof.Test262.RegExpCoercion.CoerceFlow
