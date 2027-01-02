import JModelIteratorFieldRead

/-!
Use the prototype for the method and tag. The name and length refer to the function obtained by reading next. The resulting object and key become the inputs to the helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFields
open Objects Test262
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence fetch insist emit emit_effect machine)
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open StringScripts.StringFlow (V)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)
open ArrayIteratorVM (load)
open IteratorOrigin (initial ready owner constant constant_iff expect expect_iff load_iff)
open IteratorObjects (nextKey tagKey)
open Test262.IteratorProperty (Field Test Observed KeyRead tag_resolved callable
  label target value trial writable)
open Flow.ObjectEffect (normal normal_iff)
variable {x : Source} {u : World} {p : Test262.IteratorProperty.Program}

abbrev Destination := ObjectId × Key

def method (id : ObjectId) (k : Key) : Code World Destination :=
  normal (load id nextKey 1) fun
    | .object i => .done (i,k)
    | _ => .blocked "expected a next method"

def destination (x : Source) (id : ObjectId) : Field → Code World Destination
  | .name => method id (key "name")
  | .length => method id Assign.lengthKey
  | .method => .done (id,nextKey)
  | .tag => (constant x.kind.globalId .toStringTag).bind fun _ => .done (id,tagKey)

theorem selected (ok : Started x) (f : Field) :
    Ends (destination x x.kind.owner f) x.heap (target x.kind f,label f) x.heap := by
  have read (k : Key) : Ends (method x.kind.owner k) x.heap (x.kind.nextId,k) x.heap :=
    relation.mpr <| normal_iff.mpr ⟨_,_,relation.mp (load_iff.mpr ok.owner_read),Flow.Runs.done⟩
  cases f with
  | name => exact read (key "name")
  | length => exact read Assign.lengthKey
  | method => exact relation.mpr .done
  | tag => exact AsyncMachine.bind.mpr ⟨(),_,key_run x,relation.mpr .done⟩

def identify (p : Test262.IteratorProperty.Program) :=
  owner p.subject fun id =>
    (before p.subject id p.before).bind fun _ => destination p.subject id p.field

theorem identify_iff {d : Destination} {t : StringFlags.Realm} :
    Ends (identify p) (initial p.subject) d t ↔
      Started p.subject ∧ Observed p.subject p.before ∧
      d = (target p.subject.kind p.field,label p.field) ∧ t = ready p.subject := by
  rw [identify,IteratorOrigin.owner_iff,AsyncMachine.bind]
  constructor
  · rintro ⟨ok,⟨_,s,seen,read⟩,scope⟩
    obtain ⟨observed,rfl⟩ := (before_iff ok).mp seen
    obtain ⟨same,heap⟩ := AsyncMachine.unique read (selected ok p.field)
    refine ⟨ok,observed,same,?_⟩
    cases t with
    | mk h r =>
      change h = p.subject.heap at heap
      change r = (ready p.subject).scope at scope
      subst h r
      rfl
  · rintro ⟨ok,observed,rfl,rfl⟩
    exact ⟨ok,⟨(),_,(before_iff ok).mpr ⟨observed,rfl⟩,selected ok p.field⟩,rfl⟩

end JsProof.JSCert.Registered.IteratorFields
