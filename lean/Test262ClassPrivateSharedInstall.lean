import Test262ClassPrivateSharedRead

/-!
Build the class once. Each method gets a fresh closure identity and
its standard name and length descriptors. The static or per-instance
layer stores a reference to that closure. An ordinary public getter
and a public method use distinct descriptor forms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

structure Design where
  generator : Bool
  titleOnly : Bool
  stat : Bool
  fields : Bool
  body : Datum

def Design.title (stat : Bool) (kind : Flavor) : Design :=
  let generator := match kind with | .asyncMethod => false | _ => true
  ⟨generator,true,stat,false,.undef⟩

def Script.design (s : Script) : Design :=
  match s.kind with
  | .ordinary => ⟨false,false,false,false,s.body⟩
  | .generator => ⟨true,false,false,false,s.body⟩
  | .fields => ⟨false,false,false,true,s.body⟩

def Design.label (d : Design) := if d.titleOnly then "method" else "m"

def returned (d : Datum) : Classes.Body := {result := .value (.literal d)}
def generated (d : Datum) : Classes.GeneratorBody := ⟨[],returned d⟩

def Design.function (d : Design) : FunctionMetadata.FunctionValue :=
  ⟨if d.generator then .generator else .regular,none,[],true⟩

def Design.metadata (d : Design) :=
  d.function.slots (ascii ("#" ++ d.label)) .data

def Design.allocate (d : Design) (owner : ObjectId) (h : World) : ObjectId × World :=
  if d.titleOnly then h.allocate d.metadata else
  let (fn,t) := if d.generator then Classes.allocateGenerator owner (generated d.body) h
    else Classes.allocateCode owner (returned d.body) h
  (fn,t.setNode fn d.metadata)

structure Site where
  owner : ObjectId
  proto : ObjectId
  fn : ObjectId

def Site.addr (site : Site) (i : ObjectId) (label := "m") : Address := ⟨i,site.owner,label⟩

def Design.layer (d : Design) (site : Site) : Classes.Layer :=
  let call := Classes.Action.call .self d.label (.literal .undef)
  let fields := if d.fields then [Classes.Field.mk "a" false call, ⟨"b",true,call⟩] else []
  ⟨site.owner,[(d.label,.method site.fn)],fields⟩

def Design.instanceLayer (d : Design) (site : Site) : Classes.Layer :=
  if d.stat then { owner := site.owner } else d.layer site

def Design.staticLayer (d : Design) (site : Site) : Classes.Layer :=
  if d.stat then d.layer site else { owner := site.owner }

def Site.publish (site : Site) (h : World) (stat : Bool) (name label : String)
    (getter : Bool) : Option World :=
  let (id,t) := Classes.allocateCode site.owner { result := .read .self label } h
  let desc := if getter then Descriptor.accessor (some id) none false true
    else .data (.object id) true false true
  Classes.define t (if stat then site.owner else site.proto) name desc

def Design.expose (d : Design) (site : Site) (h : World) : Option World := do
  if d.titleOnly then return ← site.publish h d.stat "getPrivateMethod" d.label false
  let t ← if d.fields then site.publish h false "bGetter" "b" true else some h
  site.publish t false "ref" d.label true

def Design.install (d : Design) (site : Site) (h : World) : World :=
  let info : Classes.Installed := ⟨site.owner,site.proto,[d.instanceLayer site]⟩
  {h with extra := {h.extra with classes := ("C",info)::h.extra.classes}}

def Design.build (d : Design) : Option (Site × World) := do
  let (cls,h) ← Classes.links Classes.empty none
  let (fn,t) := d.allocate cls.ctor h
  let site : Site := ⟨cls.ctor,cls.proto,fn⟩
  let visible ← d.expose site t
  let (.normal (),u) ← Classes.initLayer applyCode site.owner (d.install site visible)
    (d.staticLayer site) | none
  return (site,u)

def Built (d : Design) (site : Site) (u : World) :=
  ∃ cls h t visible, Classes.links Classes.empty none = some (cls,h) ∧
    cls.ctor = site.owner ∧ cls.proto = site.proto ∧
    d.allocate cls.ctor h = (site.fn,t) ∧ d.expose site t = some visible ∧
    Classes.initLayer applyCode site.owner (d.install site visible) (d.staticLayer site) =
      some (.normal (),u)

variable {d : Design} {site : Site} {h t : World} {i fn : ObjectId}

theorem metadata_name (d : Design) :
    d.metadata.own (key "name") =
      some (.data (.primitive (.text (ascii ("#" ++ d.label)))) false false true) := rfl

theorem metadata_length (d : Design) :
    d.metadata.own (key "length") =
      some (.data (.primitive (.number (.ofNat 0))) false false true) := rfl

theorem lookup_head {A : Type} (i : ObjectId) (value : A) (xs : List (ObjectId × A)) :
    Classes.lookup i ((i,value)::xs) = some value := by rw [Classes.lookup,ite_eq_left rfl]

theorem allocated (made : d.allocate i h = (fn,t)) :
    h.node fn = none ∧ t.node fn = some d.metadata ∧
      (if d.titleOnly then t.extra = h.extra
       else if d.generator then Classes.lookup fn t.extra.generators = some (i,generated d.body)
       else Classes.lookup fn t.extra.functions = some ⟨i,returned d.body⟩) := by
  let next := (h.allocate {}).2
  have fresh : next.node h.nodes.length = some {} := h.node_allocate {}
  obtain ⟨gen,only,stat,fields,body⟩ := d
  cases only with
  | true =>
    cases made
    exact ⟨h.allocate_fresh (Design.mk gen true stat fields body).metadata,h.node_allocate _,rfl⟩
  | false =>
    cases gen <;> cases made
    · exact ⟨h.allocate_fresh {},Heap.node_setNode fresh _,
        lookup_head h.nodes.length (Classes.Code.mk i (returned body)) h.extra.functions⟩
    · exact ⟨h.allocate_fresh {},Heap.node_setNode fresh _,
        lookup_head h.nodes.length (i,generated body) h.extra.generators⟩

theorem title_projection (stat : Bool) (kind : Flavor) (i : ObjectId) (h : World) :
    (Design.title stat kind).allocate i h =
      h.allocate ((Design.title stat .generator).metadata) := by
  cases kind <;> rfl

theorem build_iff : d.build = some (site,h) ↔ Built d site h := by
  constructor
  · intro ok
    obtain ⟨⟨cls,t⟩,links,rest⟩ := unpack ok
    obtain ⟨visible,exposed,rest⟩ := unpack rest
    obtain ⟨⟨out,_⟩,initialized,done⟩ := unpack rest
    cases out <;> cases done
    exact ⟨cls,t,_,visible,links,rfl,rfl,rfl,exposed,initialized⟩
  · rintro ⟨cls,t,_,_,links,owner,proto,closure,exposed,initialized⟩
    have same : (⟨cls.ctor,cls.proto,site.fn⟩ : Site) = site := by rw [owner,proto]
    unfold Design.build
    refine repack links ?_
    dsimp only
    rw [closure]
    dsimp only
    rw [same,owner]
    exact repack exposed (repack initialized rfl)
end JsProof.Test262.ClassPrivateShared
