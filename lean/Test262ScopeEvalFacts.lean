import Test262ScopeEvalState

/-!
Predict the probe value independently of the expected assertions.
The affected name can be observed both before and after the eval
when the second initializer introduces it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

variable {p : Activation} {s t : Store} {v : Option Datum} {a : Piece}
  {r : Report} {strict : Bool} {text : Text}

theorem PieceRan.plain (ran : PieceRan a strict p s t) (old : Tracks p s v)
    (formal : p.outer ≠ a.name) (dest : p.outer ≠ a.save.destination)
    (blank : a.text = none) : Tracks p t v := by
  obtain ⟨next,_,did,stamped,rfl⟩ := ran
  rw [blank] at did
  cases did
  exact (old.save dest stamped).write _ formal _

def visible (strict : Bool) (d : Inner.Declaration) : Option Datum :=
  if strict then none else some (d.initial.getD .undef)

theorem PieceRan.with_eval (ran : PieceRan a strict p s t) (old : Tracks p s none)
    (formal : p.outer ≠ a.name) (dest : p.outer ≠ a.save.destination)
    (input : a.text = some text) :
    ∃ d, Inner.Parsed text d ∧ d.name = p.outer ∧ Tracks p t (visible strict d) := by
  obtain ⟨next,_,did,stamped,rfl⟩ := ran
  rw [input] at did
  cases did with
  | isolated called same _ =>
    exact ⟨_,called.1,same,(old.save dest stamped).write _ formal _⟩
  | caller called same _ =>
    exact ⟨_,called.1,same,((old.localBinding same).save dest stamped).write _ formal _⟩

theorem Executed.finish (ran : Executed strict p r) (names : Layout p) (prior : Tracks p r.ready v) :
    Tracks p r.final v := by
  have body := ran.body
  cases later : p.body with
  | none =>
    rw [later,bodyCapture] at body
    rw [← Option.some.inj body]
    exact prior
  | some c =>
    rw [later,bodyCapture] at body
    exact prior.save (names.later _ later) body

theorem Executed.timeline (ran : Executed strict p r) (valid : p.valid = true) :
    ∃ text d, Inner.Parsed text d ∧ d.name = p.outer ∧ Tracks p r.final (visible strict d) ∧
      ((p.first.text = some text ∧ p.second.text = none ∧ Tracks p r.first (visible strict d)) ∨
       (p.second.text = some text ∧ p.first.text = none ∧ Tracks p r.first none)) := by
  have n := layout valid
  obtain ⟨text,_,_,_,split⟩ := executed_source ran valid
  rcases split with ⟨first,second⟩ | ⟨second,first⟩
  · obtain ⟨d,read,same,started⟩ :=
      ran.first.with_eval (beginning n) n.formal1 n.dest1 first
    have done := ran.second.plain started n.formal2 n.dest2 second
    exact ⟨text,d,read,same,ran.finish n done,.inl ⟨first,second,started⟩⟩
  · have started := ran.first.plain (beginning n) n.formal1 n.dest1 first
    obtain ⟨d,read,same,done⟩ := ran.second.with_eval started n.formal2 n.dest2 second
    exact ⟨text,d,read,same,ran.finish n done,.inr ⟨second,first,started⟩⟩

theorem Executed.prediction (ran : Executed strict p r) (valid : p.valid = true) :
    ∃ text d, Inner.Parsed text d ∧ d.name = p.outer ∧
      r.final.slot .global p.outer = some (box p.initial) ∧
      (ParameterScope.Closure.mk chain p.outer).invoke r.final =
        some (if strict then p.initial else d.initial.getD .undef) ∧
      (p.second.text = some text →
        (ParameterScope.Closure.mk chain p.outer).invoke r.first = some p.initial) := by
  obtain ⟨text,d,read,same,final,timeline⟩ := ran.timeline valid
  refine ⟨text,d,read,same,final.outer,?_,?_⟩
  · cases strict <;> exact final.invoke
  · intro second
    rcases timeline with ⟨_,blank,_⟩ | ⟨_,_,started⟩
    · rw [blank] at second; cases second
    · exact started.invoke

theorem Pass.requires_inner {effective : String} (ok : Pass strict effective) :
    ∃ ts prog text d, LexedWith lexAll strict effective ts ∧ parse ts = some prog ∧
      Inner.Parsed text d ∧
      match prog with
      | .activation a => (a.first.text = some text ∨ a.second.text = some text) ∧ d.name = a.outer
      | .conflict c => c.text = text ∧ d.name = c.localName ∧ strict = false := by
  obtain ⟨ts,prog,seen,read,valid,pass⟩ := ok
  cases prog with
  | activation a =>
    obtain ⟨_,run,_,_⟩ := pass
    obtain ⟨text,d,parsed,same,_,timeline⟩ := run.timeline valid
    refine ⟨ts,_,text,d,seen,read,parsed,?_,same⟩
    exact timeline.imp And.left And.left
  | conflict c =>
    obtain ⟨⟨d,_,parsed,sloppy,same⟩,_,_⟩ := pass
    exact ⟨ts,_,c.text,d,seen,read,parsed,rfl,same,sloppy⟩
end JsProof.Test262.ScopeEval
