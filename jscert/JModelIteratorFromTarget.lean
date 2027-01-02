import JModelIteratorFromInput
import JModelIteratorConcatScan

/-!
The forwarding object stores a separate next closure. A nullish symbol permits fallback while an invalid method must produce the observed TypeError.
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

abbrev Subject := IteratorFrom.Env × V

def allocate (o : Object) : Code Memory ObjectId := emit fun h => h.allocate o

theorem allocated (o : Object) (h : Memory) : effect (allocate o) h = some (h.allocate o) := rfl

def target (code : IteratorFrom.User) (symbols : List (Key × Descriptor)) : Code Memory Subject :=
  (allocate IteratorFrom.func).bind fun id =>
    (allocate {prototype := some root,properties := symbols ++ [(nextKey,.fresh (.object id))]}).bind
      fun i => .done (IteratorFrom.one id code,.object i)

theorem target_eq (code : IteratorFrom.User) (symbols : List (Key × Descriptor)) (h : Memory) :
    effect (target code symbols) h = some (ConcatPlan.pack (IteratorFrom.target h code symbols)) := rfl

def forward (g : Source) (value : Option Values.Datum) : Code Memory Subject :=
  (instantiate g).bind fun
    | .object i =>
      let symbols := match value with
        | none => []
        | some d => [(IteratorStream.iteratorKey,Descriptor.fresh (.primitive d))]
      target (.forward i) symbols
    | _ => .blocked "expected a generator object"

theorem forward_eq (g : Source) (value : Option Values.Datum) (h : Memory) :
    effect (forward g value) h = (IteratorFrom.forward h g value).map ConcatPlan.pack := by
  unfold forward IteratorFrom.forward
  rw [sequence,instantiate_eq]
  apply ConcatPlan.bind_map
  rintro ⟨v,t⟩
  cases v <;> rfl

theorem store_subject {act : Code Memory Subject} {h : Memory}
    {src : Option (IteratorFrom.Env × V × Memory)}
    (ran : effect act h = src.map ConcatPlan.pack) (k : Subject → Code Memory Unit) :
    store (act.bind k) h = (src >>= fun p => store (k (p.1,p.2.1)) p.2.2) := by
  rw [store_bind,ran]
  cases src <;> rfl

def forwardResult (env : IteratorFrom.Env) (v : V) (xs : List Values.Datum) : Code Memory Unit :=
  (make env v).bind fun w => compare env w xs

theorem result_eq (env : IteratorFrom.Env) (v : V) (xs : List Values.Datum) (h : Memory) :
    store (forwardResult env v xs) h = (do
      let (w,t) ← IteratorFrom.make env h v
      IteratorFrom.compare env t w xs) := by
  rw [forwardResult,store_bind,make_eq]
  apply continue_eq
  rintro ⟨w,t⟩
  exact compare_eq _ _ _ _

def fallback (g : Source) (c : IteratorFrom.Fallback) : Code Memory Unit :=
  (forward g (some c.symbol)).bind fun (env,v) =>
    match c.expected with
    | some xs => forwardResult env v xs
    | none => (convert env iterCtor v).bind fun
      | .typeError => .done ()
      | _ => .blocked "expected non-callable iterator method"

theorem fallback_eq (g : Source) (c : IteratorFrom.Fallback) (h : Memory) :
    store (fallback g c) h = IteratorFrom.fallback g h c := by
  rw [fallback,store_subject (forward_eq _ _ _),IteratorFrom.fallback]
  apply continue_eq
  rintro ⟨env,v,t⟩
  dsimp only
  cases c.expected with
  | some xs => exact result_eq _ _ _ _
  | none =>
    dsimp only
    rw [store_bind,convert_eq]
    apply continue_eq
    rintro ⟨r,z⟩
    cases r <;> rfl

theorem failed {g : Source} {c : IteratorFrom.Fallback} {h z : Memory}
    (err : c.expected = none) (ran : Ends (fallback g c) h () z) :
    ∃ env v t, Ends (forward g (some c.symbol)) h (env,v) t ∧
      Ends (IteratorConversion.run (hooks env) cfg v) t .typeError z := by
  rw [relation,store_iff,fallback_eq] at ran
  obtain ⟨env,v,t,ready,threw⟩ := IteratorFrom.failure_is_observed err ran
  refine ⟨env,v,t,?_,IteratorConversion.run_iff.mpr threw⟩
  rw [relation,Flow.Linear.runs_iff,forward_eq,ready]
  rfl

def forwards (g : Source) (xs : List Values.Datum) : Code Memory Unit :=
  (forward g none).bind fun (env,v) => forwardResult env v xs

theorem forwards_eq (g : Source) (xs : List Values.Datum) :
    store (forwards g xs) initial = IteratorFrom.forwards g xs := by
  rw [forwards,store_subject (forward_eq _ _ _),IteratorFrom.forwards]
  apply continue_eq
  rintro ⟨env,v,t⟩
  exact result_eq _ _ _ _

end JsProof.JSCert.Registered.FromClient
