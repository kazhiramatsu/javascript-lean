import Test262TemporalAccessorGet

/-!
Const declarations share a single lexical environment. Each row creates
one fresh branded object. Earlier allocations persist and later bindings
remain in their temporal dead zones until initialized.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessor
open Objects Objects.Temporal
open Projection (Scalar)
open Objects.Temporal.Options (ascii)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key str)
open Values (Text Number)

open TopLevel (Env)
open TopLevel.Constants (Declared Pending Initialized)

variable {S : Type} {r : Realm} {s : Site} {w t : World S} {strict : Bool}
  {i : ObjectId} {e g : Env} {a : Row} {rs : List Row}

inductive Bind (strict : Bool) (i : ObjectId) : Option String → Env → Env → Prop where
  | inline {e : Env} : Bind strict i none e e
  | bound {e g : Env} {x : String} : Initialized strict e (key x) (.object i) g → Bind strict i (some x) e g

theorem bind (strict : Bool) (i : ObjectId) (pending : Pending e (names (a::rs)))
    (distinct : (names (a::rs)).Nodup) :
    ∃ g, Bind strict i a.binding e g ∧ g.target = e.target ∧
      Pending g (names rs) ∧ (names rs).Nodup := by
  cases h : a.binding with
  | none =>
    rw [names,h] at distinct pending
    exact ⟨_,.inline,rfl,pending,distinct⟩
  | some x =>
    rw [names,h] at distinct pending
    obtain ⟨z,init,rest⟩ := TopLevel.Constants.start strict (.object i) distinct pending
    exact ⟨z,.bound init,init.global,rest,(List.nodup_cons.mp distinct).2⟩

structure Step (strict : Bool) (r : Realm) (s : Site) (a : Row)
    (w t : World S) (e g : Env) (i : ObjectId) : Prop where
  site : a.site = s
  resolved : Lookup strict r w a.input
  allocated : ∃ v, Converted a.input v ∧ w.create r.proto v = some (i,t) ∧
    World.Created w r.proto v i t ∧ Projection.read v s.field = some a.expected
  binding : Bind strict i a.binding e g
  value : Obtained r s t i a.expected
  exact : a.expected.Exact
  repeated : Repeated r s t i a

inductive Runs (strict : Bool) (r : Realm) (s : Site) :
    List Row → World S → Env → World S → Env → Prop where
  | nil {w : World S} {e : Env} : Runs strict r s [] w e w e
  | cons {a : Row} {w t z : World S} {e g f : Env} {i : ObjectId} {rs : List Row} : Step strict r s a w t e g i → Runs strict r s rs t g z f →
      Runs strict r s (a::rs) w e z f

theorem runs (strict : Bool) (live : Live r s w) (pending : Pending e (names rs))
    (distinct : (names rs).Nodup) (ok : ∀ a, a ∈ rs → Valid s a) :
    ∃ z f, Runs strict r s rs w e z f ∧ w.extendsHeap z ∧ f.target = e.target := by
  induction rs generalizing w e with
  | nil => exact ⟨_,_,.nil,w.unchanged,rfl⟩
  | cons a rs ih =>
    obtain ⟨site,safe,kind,v,cert,result⟩ := ok _ (.head _)
    have same : a.input.family = s.family := congrArg Site.family site
    obtain ⟨i,t,create,made⟩ := World.created w r.proto cert.spec.2
    have ext := made.2.2.2.2.2.2
    obtain ⟨g,bound,global,rest,tail⟩ := bind strict i pending distinct
    have got := obtained (live.later ext) made (cert.spec.1.trans same) result
    have first : Step strict r s a w t e g i :=
      ⟨site,live.lookup strict a.input same,⟨v,cert,create,made,result⟩,bound,got,safe,repeated kind got⟩
    obtain ⟨z,f,more,heap,keeps⟩ :=
      ih (live.later ext) rest tail (fun x m => ok x (.tail _ m))
    exact ⟨_,_,.cons first more,World.append ext heap,keeps.trans global⟩

end JsProof.Test262.TemporalAccessor
