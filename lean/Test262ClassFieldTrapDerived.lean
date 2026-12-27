import Test262ClassFieldTrapBuild

/-!
The existing default derived constructor machine forwards to the base
and initializes the object it returned. The route identifies this proxy,
its handler, and the distinct target on which this was first allocated.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

inductive Error where
  | unsupported
  | type
  | exception (v : V)

def elements (body : Option Log) (fields : List Field) (h : World) (r : Route) :
    SuperCall.Reply World Error Unit :=
  match fillVia (r.hooks body) init r.receiver h (fields.map Field.pending) with
  | none => (.error .unsupported,h)
  | some (.normal (),t) => (.ok (),t)
  | some (.typeError,t) => (.error .type,t)
  | some (.throwValue e,t) => (.error (.exception e),t)

def constructors (c : Context) (body : Option Log) (fields : List Field) :
    DefaultDerived.Methods World Error ObjectId (List V) Route where
  parent h :=
    match ClassDefault.parent c.child h with
    | (.ok fn,t) => (.ok fn,t)
    | (.error _,t) => (.error .unsupported,t)
  constructor fn := decide (fn = c.base)
  typeError := .type
  construct h _ args target :=
    match baseCall c.captured h args target with
    | none => (.error .unsupported,h)
    | some (r,u) => (.ok r,u)
  elements := elements body fields

def run (c : Context) (body : Option Log) (fields : List Field) (h : World) :=
  DefaultDerived.run (constructors c body fields) [] c.child h

variable {logged : Bool} {c : Context} {h t w : World} {r : Route}
  {body : Option Log} {fields : List Field}

theorem Started.forward (ok : Started logged c h r t) :
    (constructors c body fields).parent h = (.ok c.base,h) ∧
    (constructors c body fields).constructor c.base = true ∧
    (constructors c body fields).construct h c.base [] c.child = (.ok r,t) := by
  obtain ⟨⟨_,_,_,_,_,kind,_,_,_,_,_,parent⟩,base,_⟩ := ok
  dsimp only [constructors]
  rw [parent,kind,base]
  exact ⟨rfl,decide_eq_true rfl,rfl⟩

theorem Started.finished (ok : Started logged c h r t)
    (yes : fillVia (r.hooks body) init r.receiver t (fields.map Field.pending) =
      some (.normal (),w)) :
    run c body fields h = (.normal r,w) := by
  obtain ⟨parent,ctor,base⟩ := Started.forward (body := body) (fields := fields) ok
  refine DefaultDerived.returned_iff.mpr ⟨_,_,_,parent,ctor,base,?_⟩
  change elements body fields t r = _
  rw [elements,yes]

theorem Started.abrupt {e : V} (ok : Started logged c h r t)
    (bad : fillVia (r.hooks body) init r.receiver t (fields.map Field.pending) =
      some (.throwValue e,w)) :
    run c body fields h = (.initializer r (.exception e),w) := by
  obtain ⟨parent,ctor,base⟩ := Started.forward (body := body) (fields := fields) ok
  refine DefaultDerived.elements_error parent ctor base ?_
  change elements body fields t r = _
  rw [elements,bad]
end JsProof.Test262.ClassFieldTrap
