import Test262TemplateFlowNew

/-!
Construct after the tag has returned. Only the first observed instance has an instanceof assertion. The second observes the new template object and argument separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFlow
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
open Objects.Assign (indexKey lengthKey)
open TemplateTags (assign_read)

namespace New

structure Probe where
  literal : Segment
  expected : Text
  argument : Option Text
  observed : Option Text
  deriving Lean.ToExpr

structure Program where
  left : Probe
  right : Probe
  deriving Lean.ToExpr

def ordinary (h : Store) (i : ObjectId) : Option Unit := do
  let .object p ← property h (.object ctor.1) (key "prototype") | none
  guard (Lineage.contains h i p = some true)

theorem inherits (ok : ordinary h i = some ()) :
    ∃ p, Get FunctionNew.deny h ctor.1 (key "prototype") (.object ctor.1) h.nodes.length
      (.normal (.object p),h) ∧ Reach h i p := by
  obtain ⟨x,read,ok⟩ := unpack ok
  cases x with
  | object p =>
    exact ⟨p,property_observed read,(Lineage.contains_iff (allowed ok)).mp rfl⟩
  | _ => cases ok

def verify (first : Bool) (r : Allocation) :=
  if first then ordinary r.after r.id else some ()

structure Output where
  pointer : ObjectId
  phase : State
  save : Object
  result : Allocation
  vars : Object

def Output.after (r : Output) : State := ⟨r.result.after,r.phase.cache⟩

def site (first : Bool) : Site := ⟨0,0,if first then 0 else 1⟩

def call (first : Bool) (p : Probe) (w : State) (g : Object) : Option Output := do
  guard (global g "tag" = some (Objects.Value.object tag.1))
  let (i,u) ← request w (site first) base [p.literal]
  let t ← assign g "templateObject" (.object i)
  guard (global t "Constructor" = some (Objects.Value.object ctor.1))
  let r ← make u.heap t (want p.argument)
  let vars ← assign r.globals "instance" (.object r.id)
  guard (global vars "instance" = some (Objects.Value.object r.id))
  verify first r
  guard (global vars "templateObject" = some (Objects.Value.object i))
  guard (property r.after (.object i) (indexKey 0) =
    some (Objects.Value.primitive (.text p.expected)))
  guard (global vars "arg" = some (want p.observed))
  pure ⟨i,u,t,r,vars⟩

structure Called (first : Bool) (p : Probe) (w : State) (g : Object) (o : Output) : Prop where
  function : global g "tag" = some (Objects.Value.object tag.1)
  siteObject : Request w (site first) base [p.literal] o.pointer o.phase
  saved : assign g "templateObject" (.object o.pointer) = some o.save
  target : global o.save "Constructor" = some (Objects.Value.object ctor.1)
  built : Created o.phase.heap o.save (want p.argument) o.result
  wrote : assign o.result.globals "instance" (.object o.result.id) = some o.vars
  instanceRef : global o.vars "instance" = some (Objects.Value.object o.result.id)
  checkPrototype : verify first o.result = some ()
  template : global o.vars "templateObject" = some (Objects.Value.object o.pointer)
  value : property o.result.after (.object o.pointer) (indexKey 0) =
    some (Objects.Value.primitive (.text p.expected))
  arg : global o.vars "arg" = some (want p.observed)

theorem call_iff (good : Coherent w) :
    call first p w g = some o ↔ Called first p w g o := by
  constructor
  · intro ok
    obtain ⟨_,fn,ok⟩ := unpack ok
    obtain ⟨⟨ptr,u⟩,get,ok⟩ := unpack ok
    obtain ⟨t,save,ok⟩ := unpack ok
    obtain ⟨_,target,ok⟩ := unpack ok
    obtain ⟨r,construct,ok⟩ := unpack ok
    obtain ⟨vars,write,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨⟨⟩,checked,ok⟩ := unpack ok
    obtain ⟨_,template,ok⟩ := unpack ok
    obtain ⟨_,value,ok⟩ := unpack ok
    obtain ⟨_,arg,ok⟩ := unpack ok
    cases ok
    exact ⟨allowed fn,(request_iff good.valid).mp get,save,allowed target,
      make_iff.mp construct,write,allowed read,checked,allowed template,allowed value,allowed arg⟩
  · intro ok
    exact repack (permit ok.function) (repack ((request_iff good.valid).mpr ok.siteObject)
      (repack ok.saved (repack (permit ok.target) (repack (make_iff.mpr ok.built)
      (repack ok.wrote (repack (permit ok.instanceRef) (repack ok.checkPrototype
      (repack (permit ok.template) (repack (permit ok.value) (repack (permit ok.arg) rfl))))))))))

theorem Called.advance (ok : Called first p w g o) : Advance w o.after :=
  (TemplateCache.advance ok.siteObject).trans ok.built.advance

def execute (p : Program) : Option Unit := do
  let g ← setup
  let a ← call true p.left initial g
  let _ ← call false p.right a.after a.vars
  pure ()

def Effects (p : Program) :=
  ∃ g a b, setup = some g ∧ Called true p.left initial g a ∧ Called false p.right a.after a.vars b

theorem execute_iff : execute p = some () ↔ Effects p := by
  have start : Coherent initial := TemplateCache.empty _
  constructor
  · intro ok
    obtain ⟨g,init,ok⟩ := unpack ok
    obtain ⟨a,first,ok⟩ := unpack ok
    obtain ⟨b,second,_⟩ := unpack ok
    have one := (call_iff start).mp first
    exact ⟨_,_,_,init,one,(call_iff (one.advance.coherent start)).mp second⟩
  · rintro ⟨g,a,b,init,one,two⟩
    exact repack init (repack ((call_iff start).mpr one)
      (repack ((call_iff (one.advance.coherent start)).mpr two) rfl))

end New

end JsProof.Test262.TemplateFlow
