import JModelIteratorFromReturn
import FlowClassHeritage

/-!
A subclass retrieves the prototype by an ordinary property access and allocates its constructor and prototype as distinct objects. The inherited from method is then checked against the same wrapper prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.FromClient
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg hooks slot property fn onResult)
open Keyed.Constructor (nextKey valueKey doneKey)

open IteratorShape (heritage)
open IteratorFrom (ObjectResult)

def readPrototype (id : ObjectId) : Code Memory (Objects.Completion V) :=
  IteratorConversion.get (IteratorStream.ops ordinary) id (key "prototype") (.object id)

theorem reads : Flow.ClassHeritage.Reads Flow.Linear.machine heritage readPrototype :=
  Flow.ClassHeritage.ordinary (key := key "prototype")
    (TypedIntrinsic.dispatches (IteratorStream.call ordinary)) (fun _ _ => rfl)

def makeClass (parent : ClassDefinition.Parent) : Code Memory ObjectId :=
  .read fun h =>
    (allocate (IteratorPlan.ctorObject (h.nodes.length+1) (some parent.ctor))).bind fun id =>
      (allocate {prototype := parent.proto,properties := [(key "constructor",IteratorPlan.hidden id)]}).bind
        fun _ => .done id

theorem class_eq (parent : ClassDefinition.Parent) (h : Memory) :
    effect (makeClass parent) h = some (IteratorShape.makeClass h parent) := rfl

def derive : Code Memory ObjectId :=
  (Flow.ClassHeritage.choose heritage readPrototype (.object iterCtor)).bind fun
    | .normal parent => makeClass parent
    | _ => .blocked "expected a valid parent for Iterator subclass"

theorem derive_eq (h : Memory) : effect derive h = IteratorShape.derive h := by
  rw [derive,sequence,Flow.Linear.effect_of_implements (Flow.ClassHeritage.choose_iff reads _),
    IteratorShape.derive]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r <;> rfl

theorem derived {h t : Memory} {i : ObjectId} :
    Ends derive h i t ↔ IteratorShape.Derived h i t := by
  rw [relation,Flow.Linear.runs_iff,derive_eq,IteratorShape.derived_iff]

def inherits (out : ObjectResult) (g : Source) : Code Memory Unit :=
  (target (.simple out) []).bind fun (env,v) =>
    (make env v).bind fun w => .read fun t =>
      fetch (IteratorShape.readPrototype t iterCtor) fun proto =>
      fetch (t.node w.id) fun obj =>
      fetch obj.prototype fun p =>
      fetch (t.node p) fun parent =>
        insist (decide (parent.prototype = some proto)) <|
          derive.bind fun cls =>
            (convert env cls v).bind fun
            | .normal second => .read fun b =>
              fetch (b.node second.id) fun sub =>
                insist (decide (sub.prototype = some p)) (existing env g)
            | _ => .blocked "inherited conversion did not produce a handle"

theorem inherits_eq (out : ObjectResult) (g : Source) :
    store (inherits out g) initial = IteratorFrom.inherits out g := by
  rw [inherits,store_bind,target_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,ConcatPlan.pack]
  rw [store_bind,make_eq,IteratorFrom.inherits]
  apply continue_eq
  rintro ⟨w,t⟩
  rw [store_read,store_fetch]
  apply continue_eq
  intro proto
  rw [store_fetch]
  apply continue_eq
  intro obj
  rw [store_fetch]
  cases obj.prototype with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [store_fetch]
    apply continue_eq
    intro parent
    rw [store_test,store_bind,derive_eq]
    apply continue_eq
    intro _
    apply continue_eq
    rintro ⟨cls,u⟩
    rw [store_bind,convert_eq]
    apply continue_eq
    rintro ⟨r,b⟩
    cases r with
    | normal second =>
      dsimp only
      rw [store_read,store_fetch]
      apply continue_eq
      intro sub
      rw [store_test,existing_eq]
      rfl
    | _ => rfl

end JsProof.JSCert.Registered.FromClient
