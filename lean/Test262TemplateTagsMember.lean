import Test262TemplateTagsThis

/-!
Member calls preserve the base object in both modes. The global called context is a var binding and the observed object literal owns the fn data property.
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

theorem assign_read (ok : assign g x v = some u) : global u x = some v := by
  change LexicalDynamic.put g (key x) v = some u at ok
  unfold LexicalDynamic.put at ok
  change VariableGlobal.value u (.name x) = _
  unfold VariableGlobal.value
  change (match u.own (key x) with
    | some (.data a _ _ _) => some a
    | _ => none) = some v
  cases lookup : g.own (key x) with
  | none =>
    rw [lookup] at ok
    cases see : g.extensible with
    | false => rw [see] at ok; cases ok
    | true =>
      rw [see] at ok
      cases ok
      rw [Object.own_put]
      rfl
  | some d =>
    rw [lookup] at ok
    cases d with
    | accessor => cases ok
    | data old writable enum config =>
      cases writable with
      | false => cases ok
      | true => cases ok; rw [Object.own_put]

namespace Receiver

theorem Called.result (ok : Called strict arrow w g s expect t r) :
    expect = fromCall strict :=
  Option.some.inj (ok.checked.symm.trans (assign_read ok.assigned))

def expected (undef : Bool) : V := if undef then .undef else .object globalId

def pair (caller undef : Bool) (x y : Segment) : Option Unit := do
  let a ← call caller false home names x (expected undef)
  let _ ← call caller true a.call.after a.vars y (expected undef)
  pure ()

def Pair (caller undef : Bool) (x y : Segment) :=
  ∃ t a u b, Called caller false home names x (expected undef) t a ∧
    Called caller true a.call.after a.vars y (expected undef) u b

theorem pair_iff : pair caller undef x y = some () ↔ Pair caller undef x y := by
  have init : Coherent home := TemplateCache.empty _
  constructor
  · intro ok
    obtain ⟨a,first,ok⟩ := unpack ok
    obtain ⟨b,second,_⟩ := unpack ok
    obtain ⟨t,one⟩ := (call_iff init).mp first
    have next := ((built ..).trans (advance one.applied.issued)).coherent init
    obtain ⟨u,two⟩ := (call_iff next).mp second
    exact ⟨t,a,u,b,one,two⟩
  · rintro ⟨t,a,u,b,one,two⟩
    have next := ((built ..).trans (advance one.applied.issued)).coherent init
    exact repack ((call_iff init).mpr ⟨t,one⟩) (repack ((call_iff next).mpr ⟨u,two⟩) rfl)

theorem Pair.mode (ok : Pair caller undef x y) : caller = undef := by
  obtain ⟨_,_,_,_,one,_⟩ := ok
  have same := one.result
  cases caller <;> cases undef <;> first | rfl | cases same

def memberVars := VariableHoist.allocate false (["context","obj"].map key)
def lit : Object := {prototype := some 0}
def slot := home.heap.allocate lit
def tag := FunctionNew.ordinary slot.2 "fn" 0
def record := lit.put (key "fn") (.fresh (.object tag.1))
def created : State := ⟨tag.2.setNode slot.1 record,[]⟩

theorem member_layout :
    slot.1 = 6 ∧ tag.1 = 8 ∧ created.heap.node 6 = some record ∧
    created.heap.node 8 = some (FunctionNew.ordinaryFunction "fn" 0 7) ∧
    property created.heap (.object 6) (key "fn") = some (Objects.Value.object 8) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def member (caller : Bool) (s : Segment) : Option Unit := do
  let g ← assign memberVars "obj" (.object slot.1)
  guard (global g "obj" = some (Objects.Value.object slot.1))
  guard (property created.heap (.object slot.1) (key "fn") = some (Objects.Value.object tag.1))
  let a ← applyTag (env g) created 0 (plain s)
  let (receiver,_) ← Objects.ArrayCallback.bindThis deny globalId caller a.after.heap (.object slot.1)
  let t ← assign g "context" receiver
  guard (global t "context" = global t "obj")
  guard (global t "obj" = some (Objects.Value.object slot.1))

structure Member (s : Segment) (g : Object) (a : Application) (t : Object) : Prop where
  object : assign memberVars "obj" (.object slot.1) = some g
  baseRef : global g "obj" = some (Objects.Value.object slot.1)
  lookup : property created.heap (.object slot.1) (key "fn") = some (Objects.Value.object tag.1)
  evaluated : Applied (env g) created 0 (plain s) a
  saved : assign g "context" (.object slot.1) = some t
  observed : global t "context" = global t "obj"
  preserved : global t "obj" = some (Objects.Value.object slot.1)

theorem member_iff :
    member caller s = some () ↔ ∃ g a t, Member s g a t := by
  have init : Coherent created := TemplateCache.empty _
  constructor
  · intro ok
    obtain ⟨g,obj,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,tagRef,ok⟩ := unpack ok
    obtain ⟨a,call,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,bind,ok⟩ := unpack ok
    cases Option.some.inj (Objects.ArrayCallback.object_this.symm.trans bind)
    obtain ⟨t,save,ok⟩ := unpack ok
    obtain ⟨_,seen,same⟩ := unpack ok
    exact ⟨g,a,t,obj,allowed read,allowed tagRef,(apply_iff init).mp call,save,
      allowed seen,allowed same⟩
  · rintro ⟨g,a,t,obj,read,tagRef,call,save,seen,same⟩
    exact repack obj (repack (permit read) (repack (permit tagRef)
      (repack ((apply_iff init).mpr call) (repack Objects.ArrayCallback.object_this
      (repack save (repack (permit seen) (permit same)))))))

theorem Member.reference (ok : Member s g a t) (caller : Bool) :
    Objects.Get FunctionNew.deny created.heap slot.1 (key "fn") (.object slot.1)
      created.heap.nodes.length (.normal (.object tag.1),created.heap) ∧
    Objects.ArrayCallback.BindsThis deny globalId a.after.heap caller
      (.object slot.1) (.object slot.1) a.after.heap ∧
    global t "context" = some (Objects.Value.object slot.1) :=
  ⟨property_observed ok.lookup, Objects.ArrayCallback.bindThis_iff.mp
    Objects.ArrayCallback.object_this,assign_read ok.saved⟩

end Receiver

end JsProof.Test262.TemplateTags
