import Test262TemplateTagsList

/-!
The tag's formal bindings are compared to the actual script variables after the observable calls++ effect. The arguments length result is independent of mapped versus unmapped representation here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTags
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open TemplateSteps (collect collect_iff Collected)

namespace Arguments

def arityAndCalls (g : Object) (probe : Probe) (a : Application) : Option Unit := do
  guard (a.actual.length = probe.arity)
  guard (global g "calls" = some (num probe.calls))

structure End where
  tag : Application
  vars : Object

def env (p : Script) (g : Object) : Environment := ⟨g,ordinary.1,p.result⟩

def index (many : Bool) : Nat := if many then 1 else 0

def inspect (many : Bool) (t : Object) (p : Script) (a : Application) : Option Unit :=
  if many then checkFormals t p.returned a else some ()

def run (p : Script) (g : Object) (w : State) (many : Bool) (pr : Probe) : Option End := do
  let s ← reset g
  let a ← applyTag (env p s) (target w pr many).2 (index many) pr.code
  let t ← increment s
  inspect many t p a
  arityAndCalls t pr a
  pure ⟨a,t⟩

structure Ran (p : Script) (g : Object) (w : State) (many : Bool) (pr : Probe)
    (s : Object) (r : End) : Prop where
  resetCount : reset g = some s
  tag : Applied (env p s) (target w pr many).2 (index many) pr.code r.tag
  zero : global s "calls" = some (num 0)
  first : assign s "calls" (num 1) = some r.vars
  bound : many = true → Bound r.vars p.returned r.tag
  arity : r.tag.actual.length = pr.arity
  calls : global r.vars "calls" = some (num pr.calls)

theorem run_iff (start : Coherent w) :
    run p g w many pr = some r ↔ ∃ s, Ran p g w many pr s r := by
  have valid := (prepared w pr many).1.coherent start
  constructor
  · intro ok
    obtain ⟨s,init,ok⟩ := unpack ok
    obtain ⟨a,call,ok⟩ := unpack ok
    obtain ⟨u,calls,ok⟩ := unpack ok
    obtain ⟨⟨⟩,formals,ok⟩ := unpack ok
    obtain ⟨_,observed,ok⟩ := unpack ok
    obtain ⟨_,arity,count⟩ := unpack observed
    cases ok
    obtain ⟨zero,one⟩ := increment_iff.mp calls
    refine ⟨s,init,(apply_iff valid).mp call,zero,one,?_,allowed arity,allowed count⟩
    intro yes
    subst many
    exact checkFormals_iff.mp formals
  · rintro ⟨s,init,call,zero,one,checks,arity,count⟩
    refine repack init (repack ((apply_iff valid).mpr call)
      (repack (increment_iff.mpr ⟨zero,one⟩) ?_))
    have seen : arityAndCalls r.vars pr r.tag = some () :=
      repack (permit arity) (permit count)
    cases many with
    | true => exact repack (checkFormals_iff.mpr (checks rfl)) (repack seen rfl)
    | false => exact repack (show inspect false _ _ _ = some () from rfl) (repack seen rfl)

theorem Ran.arityCheck (step : Ran p g w many pr s r) (strict : Bool) :
    CallArguments.count (CallArguments.make strict r.tag.actual) = some (num pr.arity) ∧
    pr.code.parts.length = pr.arity :=
  ⟨by rw [CallArguments.count_actual,step.arity],step.tag.length.symm.trans step.arity⟩

theorem Ran.valid (step : Ran p g w many pr s r) (good : Coherent w) :
    Coherent r.tag.after :=
  ((prepared ..).1.trans (advance step.tag.issued)).coherent good

def runBoth (p : Script) : Option Unit := do
  let g ← beginScript p
  let a ← run p g initial false p.simple
  let _ ← run p a.vars a.tag.after true p.many
  pure ()

def Observed (p : Script) :=
  ∃ g a b u v, beginScript p = some g ∧ Ran p g initial false p.simple u a ∧
    Ran p a.vars a.tag.after true p.many v b

theorem both_iff : runBoth p = some () ↔ Observed p := by
  have start : Coherent initial := TemplateCache.empty _
  constructor
  · intro ok
    obtain ⟨g,created,ok⟩ := unpack ok
    obtain ⟨a,left,ok⟩ := unpack ok
    obtain ⟨b,right,_⟩ := unpack ok
    obtain ⟨u,one⟩ := (run_iff start).mp left
    obtain ⟨v,two⟩ := (run_iff (one.valid start)).mp right
    exact ⟨g,a,b,u,v,created,one,two⟩
  · rintro ⟨g,a,b,u,v,created,one,two⟩
    exact repack created (repack ((run_iff start).mpr ⟨u,one⟩)
      (repack ((run_iff (one.valid start)).mpr ⟨v,two⟩) rfl))

theorem disjoint (first : Ran p g initial false p.simple u a)
    (second : Ran p a.vars a.tag.after true p.many v b) :
    Apart a.tag.id b.tag.id :=
  (identity ((prepared ..).1.coherent (TemplateCache.empty _)) first.tag.issued
    (prepared ..).1 second.tag.issued).2.2.1 (by intro equality; cases equality)

end Arguments

end JsProof.Test262.TemplateTags
