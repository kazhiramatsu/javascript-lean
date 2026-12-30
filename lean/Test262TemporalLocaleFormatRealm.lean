import Test262TemporalLocaleFormatBag
import ObjectGlobalBindingRules

/-!
Use own data or the actual prototype chain for the projected
options. Bind receivers as either lexical constants or Script variables.
The latter get a non-configurable global data property.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLocaleFormat
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Style create format target)
open TemporalStringPrecision (Saved Bound)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {p : Program}
  {i j : ObjectId} {v : Payload} {b : Bag} {c : Calendar} {q : Request} {a : Call}
  {x : Text} {e : Expected} {strict : Bool}

structure Live (r : Realm) (f : Family) (w : World S) : Prop where
  first : TemporalBuiltin.ValueSlot w.heap r.root f.name r.ctor
  proto : TemporalBuiltin.PrototypeSlot w.heap r.ctor (r.prototype f)
  method : TemporalBuiltin.ValueSlot w.heap (r.prototype f) "toLocaleString" r.fn
  ctor : r.calls r.ctor = true
  callable : r.calls r.fn = true
  clean : ∃ o, w.heap.node r.objectProto = some o ∧ o.prototype = none ∧
    ∀ k : KeyPart, o.own (key k.name) = none

theorem Live.keep (h : Live r f w) (ext : w.extendsHeap t) : Live r f t := by
  obtain ⟨o,node,rest⟩ := h.clean
  exact ⟨TemporalBrand.keeps ext h.first,TemporalBrand.keeps ext h.proto,
    TemporalBrand.keeps ext h.method,h.ctor,h.callable,⟨_,(ext.2 _ _ node).1,rest⟩⟩

def world (f : Family) : World Unit :=
  ⟨⟨[TemporalInvalid.Example.box f.name 3,{}, {},TemporalBuiltin.Example.owner 4,
      TemporalInvalid.Example.box "toLocaleString" 5,{}],()⟩,fun _ => none,0⟩

theorem live (f : Family) : Live TemporalInvalid.Example.realm f (world f) :=
  ⟨⟨_,rfl,Object.own_put _ _ _⟩,⟨_,rfl,rfl⟩,⟨_,rfl,Object.own_put _ _ _⟩,
    rfl,rfl,⟨{},rfl,rfl,fun _ => rfl⟩⟩

def ReadsOptions (w : World S) (j : ObjectId) (b : Bag) : Prop :=
  ∀ k : KeyPart, ∀ op, Get op w.heap j (key k.name) (.object j) 2
    (.normal (optionValue b.options k),w.heap)

theorem reads (h : Live r f w) (node : w.heap.node j = some (b.object r)) :
    ReadsOptions w j b := by
  intro k op
  have field := own r b k
  rw [← lookup]
  cases hit : prop b k with
  | some v =>
    rw [hit] at field
    exact ⟨_,Search.own node field,Objects.Read.data⟩
  | none =>
    rw [hit] at field
    have link := parent r b
    obtain ⟨o,n,endOfChain,clean⟩ := h.clean
    have parentCases : b.proto r = none ∨ b.proto r = some r.objectProto := by
      cases b <;> first | exact .inl rfl | exact .inr rfl
    rcases parentCases with no|yes
    · exact ⟨_,Search.missing node field (link.trans no),Objects.Read.absent⟩
    · exact ⟨_,Search.parent node field (link.trans yes)
        (.missing n (clean k) endOfChain),Objects.Read.absent⟩

def Bind (strict : Bool) (p : Program) (i : ObjectId) :=
  if p.declaredVar then
    ∀ global : Object, global.own (key p.binding) = none → global.extensible = true →
      ∃ s t, (TopLevel.Env.mk global []).declare (.script strict) (key p.binding) .variable = some s ∧
        s.read (.script strict) (key p.binding) = some .undef ∧
        s.assign (.script strict) (key p.binding) (.object i) = some t ∧
        t.read (.script strict) (key p.binding) = some (.object i) ∧
        t.target.own (key p.binding) = some (TopLevel.varProperty (.object i))
  else TemporalBuiltin.Bound strict p.binding i

theorem bind (strict : Bool) (p : Program) (i : ObjectId) : Bind strict p i := by
  unfold Bind
  split
  · intro global fresh extensible
    obtain ⟨s,t,dec,before,_,assign,after,slot,_⟩ :=
      TopLevel.script_shadow (env := ⟨global,[]⟩) rfl fresh extensible strict (.object i)
    exact ⟨s,t,dec,before,assign,after,slot⟩
  · exact TemporalBuiltin.bound _ _ _

end JsProof.Test262.TemporalLocaleFormat
