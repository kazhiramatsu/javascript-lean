import FlowTemporalParametersRequest

/-!
Resolve the constructor and its callability first. Evaluate arguments,
convert them, read the prototype, then allocate the object. Its identity
and payload are VM results, so the following helper can consume them
without asking for any candidate object or heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


open TemporalWorld (path path_step slot)
open TemporalFields (create create_iff)

def construct (strict : Bool) (r : Realm) (s : Seed) (h : Helper)
    (x : Row) (e : Env) : Code S (ObjectId × Payload) :=
  seq (path strict e.target r.root r.ctor (TemporalNewRequired.target h.family)) <|
    seq (ensure (r.calls r.ctor)) <|
    (input (.script strict) e h s x).bind fun val =>
      seq (slot r.ctor ConstructorRealm.protoKey (.object (r.prototype h.family))) <|
        (create (fun _ => r.prototype h.family) val).bind fun i => .done (i,val)

theorem construct_iff :
    Runs sys (construct strict r s h x e) w (i,v) t ↔ Constructed strict r s h x e w i v t := by
  rw [construct,path_step,test_step,Runs.bind_iff]
  constructor
  · rintro ⟨resolved,callable,val,_,eval,after⟩
    obtain ⟨args,parsed,rfl⟩ := input_iff.mp eval
    rw [read_step,Runs.bind_iff] at after
    obtain ⟨proto,j,u,alloc,done⟩ := after
    cases done
    obtain ⟨made,new⟩ := create_iff.mp alloc
    exact ⟨resolved,callable,args,TemporalConstruct.valid parsed,proto,
      request parsed proto made,new⟩
  · intro ok
    obtain ⟨parsed,made⟩ := actual ok
    exact ⟨ok.lookup,ok.callable,v,w,input_iff.mpr ⟨ok.args,parsed,rfl⟩,read_step.mpr
      ⟨ok.prototype,Runs.bind_iff.mpr ⟨_,_,create_iff.mpr ⟨made,ok.created⟩,.done⟩⟩⟩

theorem next_index (made : Constructed strict r s h x e w i v t) :
    i = w.heap.nodes.length ∧ t.heap.nodes.length = w.heap.nodes.length + 1 ∧
      t.internal i = some v ∧ w.extendsHeap t := by
  have step := (actual made).2
  rw [World.create,ite_eq_left made.created.1] at step
  cases step
  exact ⟨rfl,by simp only [World.push,Heap.allocate,List.length_append,List.length_singleton],
    made.created.2.2.2.1,made.created.2.2.2.2.2.2⟩

end JsProof.Test262.TemporalParametersComposition
