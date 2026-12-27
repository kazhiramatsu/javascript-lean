import Test262SuperErrorsWrite

/-!
The first assignment creates an own data property. Freezing the receiver
fixes it and blocks the second write. Verify both own-property assertions
against the final heap even when only the exception is observed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Host Scope Name)
open JsProof.Test262.Runtime (Lexeme)

def Freeze.verify (f : Freeze) (s : Scope) (h : World) : Option World := do
  let o ← h.node s.self
  guard (decide (o.extensible = false))
  guard (decide (o.own (key "x") = some (.data (num f.before) false true false)))
  guard (decide (o.own (key "y") = none))
  match f.caught with
  | some want =>
    guard (decide (s.strict = true))
    let (err,t) ← catchError h .typeError
    guard (want.agrees t err none)
    return t
  | none =>
    guard (decide (s.strict = false))
    return h

def Freeze.run (f : Freeze) (s : Scope) (h : World) : Option World := do
  let (true,t) ← set s f.first (num f.before) h | none
  let (.normal true,u) ← Integrity.run Integrity.ordinary t s.self (.set .frozen) | none
  let (false,w) ← set s f.second (num f.after) u | none
  f.verify s w

def Freeze.Conclusion (f : Freeze) (s : Scope) (w t : World) :=
  ∃ o, w.node s.self = some o ∧ o.extensible = false ∧
    o.own (key "x") = some (.data (num f.before) false true false) ∧
    o.own (key "y") = none ∧
    match f.caught with
    | some want => s.strict = true ∧
      ∃ err, catchError w .typeError = some (err,t) ∧ want.agrees t err none = true
    | none => s.strict = false ∧ w = t

def Freeze.Passed (f : Freeze) (s : Scope) (h z : World) :=
  ∃ t u w, Written s f.first (num f.before) h true t ∧
    Integrity.Runs Integrity.ordinary t s.self (.set .frozen) (.normal true,u) ∧
    Written s f.second (num f.after) u false w ∧ f.Conclusion s w z

variable {f : Freeze} {s : Scope} {h t u w z : World}

theorem verify_iff : f.verify s w = some z ↔ f.Conclusion s w z := by
  constructor
  · intro ok
    unfold Freeze.verify at ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨_,closed,ok⟩ := unpack ok
    obtain ⟨_,x,ok⟩ := unpack ok
    obtain ⟨_,y,ok⟩ := unpack ok
    refine ⟨o,node,of_decide_eq_true (guarded closed),of_decide_eq_true (guarded x),
      of_decide_eq_true (guarded y),?_⟩
    cases choice : f.caught <;> rw [choice] at ok
    · obtain ⟨_,sloppy,done⟩ := unpack ok
      cases done
      exact ⟨of_decide_eq_true (guarded sloppy),rfl⟩
    · obtain ⟨_,strict,ok⟩ := unpack ok
      obtain ⟨⟨e,_⟩,caught,ok⟩ := unpack ok
      obtain ⟨_,test,done⟩ := unpack ok
      cases done
      exact ⟨of_decide_eq_true (guarded strict),e,caught,guarded test⟩
  · rintro ⟨o,node,locked,x,y,observed⟩
    rw [Freeze.verify,node]
    dsimp only [Bind.bind,Option.bind]
    rw [decide_eq_true locked,decide_eq_true x,decide_eq_true y]
    cases choice : f.caught <;> rw [choice] at observed
    · obtain ⟨sloppy,rfl⟩ := observed
      rw [sloppy];rfl
    · obtain ⟨strict,err,caught,test⟩ := observed
      rw [strict,caught]
      dsimp only [guard,ite_true]
      rw [test];rfl

theorem freeze_iff : f.run s h = some z ↔ f.Passed s h z := by
  constructor
  · intro ok
    unfold Freeze.run at ok
    obtain ⟨⟨a,t⟩,first,rest⟩ := unpack ok
    cases a <;> try cases rest
    obtain ⟨⟨tag,u⟩,freeze,rest⟩ := unpack rest
    cases tag with
    | normal done =>
      cases done <;> try cases rest
      obtain ⟨⟨b,w⟩,second,rest⟩ := unpack rest
      cases b <;> try cases rest
      exact ⟨t,u,w,set_iff.mp first,Integrity.run_iff.mp freeze,set_iff.mp second,
        verify_iff.mp rest⟩
    | _ => cases rest
  · rintro ⟨t,u,w,first,freeze,second,ok⟩
    rw [Freeze.run,set_iff.mpr first]
    dsimp only [Bind.bind,Option.bind]
    rw [Integrity.run_iff.mpr freeze]
    dsimp only
    rw [set_iff.mpr second]
    exact verify_iff.mpr ok

theorem Freeze.Passed.assignments (ok : f.Passed s h z) :
    ∃ t u w,
      Objects.Assignment.Executes (assign s f.first (num f.before)) h (.normal (num f.before),t) ∧
      Integrity.Runs Integrity.ordinary t s.self (.set .frozen) (.normal true,u) ∧
      Objects.Assignment.Executes (assign s f.second (num f.after)) u
        (completion s.strict false (num f.after),w) ∧ f.Conclusion s w z := by
  obtain ⟨t,u,w,first,freeze,second,ok⟩ := ok
  have created := first.executed
  have okFirst : completion s.strict true (num f.before) = .normal (num f.before) := by
    cases s.strict <;> rfl
  rw [okFirst] at created
  exact ⟨t,u,w,created,freeze,second.executed,ok⟩
end JsProof.Test262.SuperErrors
