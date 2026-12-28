import Test262TemplateTagsActual

/-!
A factory is called as a bare global binding. A returned ordinary tag performs its own this binding. An arrow captures the factory's this binding. The body only assigns the resolved receiver to context.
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

namespace Receiver

open Objects.ArrayCallback (bindThis BindsThis bindThis_iff)

def globalId := 5
def home : State := ⟨(ArrowBindings.initial.allocate {prototype := some 0}).2,[]⟩
def deny : Objects.Assign.Boxing Unit := fun _ _ => none

def fromCall (strict : Bool) : V := if strict then .undef else .object globalId

theorem bare (strict h) :
    BindsThis deny globalId h strict .undef (fromCall strict) h := by
  cases strict
  · exact .undef
  · exact .exactValue

def choose (strict arrow : Bool) (h : Store) (thisArg : V) : Option V := do
  let (outer,_) ← bindThis deny globalId strict h .undef
  if arrow then
    let ctx := ArrowCapture.Context.function ⟨outer,none⟩ []
    pure (ArrowCapture.Context.lexical ctx []).thisEnvironment.receiver
  else
    pure (← bindThis deny globalId strict h thisArg).1

/-- Capture is independent of the tag's thisArgument. Ordinary expression
results and identifier calls both supply undefined in this fragment. -/
theorem lexical (strict h receiver) :
    choose strict true h receiver = some (fromCall strict) := by
  cases strict <;> rfl

theorem unqualified (strict arrow h) :
    choose strict arrow h .undef = some (fromCall strict) := by
  cases arrow <;> cases strict <;> rfl

theorem explicit (strict h id) :
    choose strict false h (.object id) = some (.object id) := by
  cases strict <;> rfl

def arrowFn := GeneratorMeta.fn 1 "" 0

def factory (w : State) := closure w "fn" 0

def close (w : State) (arrow : Bool) : State :=
  let v := (factory w).2
  if arrow then ⟨(v.heap.allocate arrowFn).2,v.cache⟩ else (closure v "" 0).2

theorem built (w arrow) : Advance w (close w arrow) := by
  have make : Advance w (factory w).2 := (allocated ..).1
  cases arrow
  · exact make.trans (allocated ..).1
  · exact make.trans (TemplateCache.grows fun _ _ old => Heap.allocate_preserves old _)

def names := VariableHoist.allocate false (["context","fn"].map key)
def clear (g : Object) := assign g "context" (.primitive .null)
def publish (w : State) (g : Object) := assign g "fn" (.object (factory w).1)

def before (w : State) (g : Object) (arrow : Bool) : Option Object :=
  if arrow then do clear (← publish w g)
  else do publish w (← clear g)

def env (g : Object) : Environment := ⟨g,0,[]⟩
def pos (arrow : Bool) := if arrow then 1 else 0
def plain (s : Segment) : Code := ⟨s,[]⟩

structure Finished where
  call : Application
  vars : Object

def call (strict arrow : Bool) (w : State) (g : Object) (s : Segment) (expect : V) :
    Option Finished := do
  let t ← before w g arrow
  guard (global t "fn" = some (Objects.Value.object (factory w).1))
  let a ← applyTag (env t) (close w arrow) (pos arrow) (plain s)
  let receiver ← choose strict arrow a.after.heap .undef
  let u ← assign t "context" receiver
  guard (global u "context" = some expect)
  pure ⟨a,u⟩

structure Called (strict arrow : Bool) (w : State) (g : Object) (s : Segment) (expect : V)
    (t : Object) (r : Finished) : Prop where
  installed : before w g arrow = some t
  resolved : global t "fn" = some (Objects.Value.object (factory w).1)
  applied : Applied (env t) (close w arrow) (pos arrow) (plain s) r.call
  assigned : assign t "context" (fromCall strict) = some r.vars
  checked : global r.vars "context" = some expect

theorem call_iff (good : Coherent w) :
    call strict arrow w g s expect = some r ↔ ∃ t, Called strict arrow w g s expect t r := by
  have ready := (built w arrow).coherent good
  constructor
  · intro ok
    obtain ⟨t,start,ok⟩ := unpack ok
    obtain ⟨_,resolve,ok⟩ := unpack ok
    obtain ⟨a,args,ok⟩ := unpack ok
    obtain ⟨x,choose,ok⟩ := unpack ok
    cases Option.some.inj ((unqualified ..).symm.trans choose)
    obtain ⟨u,store,ok⟩ := unpack ok
    obtain ⟨_,asserted,ok⟩ := unpack ok
    cases ok
    exact ⟨t,start,allowed resolve,(apply_iff ready).mp args,store,allowed asserted⟩
  · rintro ⟨t,start,resolve,args,store,asserted⟩
    exact repack start (repack (permit resolve) (repack ((apply_iff ready).mpr args)
      (repack (unqualified ..) (repack store (repack (permit asserted) rfl)))))

end Receiver

end JsProof.Test262.TemplateTags
