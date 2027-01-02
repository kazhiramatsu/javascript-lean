import JModelIteratorFromTarget

/-!
Construct an accessor-bearing prototype and an instance. A getter that raises the harness error is observed through the thrown object's constructor, with the getter's final heap.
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

def configure (src : Option Source) (id ctor : ObjectId) : Code Memory Subject :=
  let code := match src with
    | some g => IteratorFrom.User.generate g
    | none => .failed
  (Flow.Plan.action (fun z => IteratorTrace.instanceOf z ctor) "failed to create test instance").bind
    fun obj => .done (⟨[(id,code)],src⟩,.object obj)

theorem configure_eq (src : Option Source) (id ctor : ObjectId) (h : Memory) :
    effect (configure src id ctor) h = (do
      let code := match src with
        | some g => IteratorFrom.User.generate g
        | none => .failed
      let (obj,z) ← IteratorTrace.instanceOf h ctor
      return (⟨[(id,code)],src⟩,.object obj,z) : Option (IteratorFrom.Env × V × Memory)).map
        ConcatPlan.pack := by
  unfold configure
  rw [sequence,Flow.Linear.action]
  apply ConcatPlan.bind_map
  rintro ⟨i,t⟩
  rfl

def getter (src : Option Source) : Code Memory Subject :=
  (allocate IteratorFrom.func).bind fun id => .read fun t =>
    (allocate (IteratorPlan.ctorObject (t.nodes.length + 1) (some functionProto))).bind fun ctor =>
      (allocate {prototype := some root, properties := [(key "constructor",IteratorPlan.hidden ctor),
        (nextKey,.accessor (some id) none false true)]}).bind fun _ =>
          configure src id ctor

theorem getter_eq (src : Option Source) (h : Memory) :
    effect (getter src) h = (IteratorFrom.getter h src).map ConcatPlan.pack := by
  rw [getter,sequence,allocated]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [effect,sequence,allocated]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [sequence,allocated]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [configure_eq]
  rfl

def throwing : Code Memory Unit :=
  (getter none).bind fun (env,v) => (convert env iterCtor v).bind fun
    | .throwValue (.object i) => .read fun z =>
      fetch (IteratorPlan.initial.extra.errors.lookup "Test262Error") fun ctor =>
        insist (decide (staticRead z i (key "constructor") = some (.object ctor))) (.done ())
    | _ => .blocked "expected Test262Error from next getter"

theorem throwing_eq : store throwing initial = IteratorFrom.throwing := by
  rw [throwing,store_subject (getter_eq _ _),IteratorFrom.throwing]
  apply continue_eq
  rintro ⟨env,v,t⟩
  dsimp only
  rw [store_bind,convert_eq]
  apply continue_eq
  rintro ⟨r,z⟩
  cases r with
  | throwValue err =>
    cases err with
    | object i =>
      dsimp only
      rw [store_read,store_fetch]
      apply continue_eq
      intro ctor
      rw [store_test]
      rfl
    | _ => rfl
  | _ => rfl

theorem thrown {z : Memory} (ran : Ends throwing initial () z) :
    ∃ env v t i ctor, Ends (getter none) initial (env,v) t ∧
      Ends (IteratorConversion.run (hooks env) cfg v) t (.throwValue (.object i)) z ∧
      IteratorPlan.initial.extra.errors.lookup "Test262Error" = some ctor ∧
      Get (IteratorFrom.call env) z i (key "constructor") (.object i) z.nodes.length
        (.normal (.object ctor),z) := by
  rw [relation,store_iff,throwing_eq] at ran
  obtain ⟨env,v,t,i,ctor,made,raised,kind,lookup⟩ := IteratorFrom.threw ran
  refine ⟨env,v,t,i,ctor,?_,IteratorConversion.run_iff.mpr raised,kind,lookup⟩
  rw [relation,Flow.Linear.runs_iff,getter_eq,made]
  rfl

end JsProof.JSCert.Registered.FromClient
