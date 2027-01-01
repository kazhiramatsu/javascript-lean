import FlowTemporalParametersArguments

/-!
Relate constructor entry to the primitive steps on both sides. One
concrete no-hook observation suffices to recover the actual conversion
and allocation, because prototype lookup already holds for all calls.
The new object's internal slot determines the converted value uniquely.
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


theorem request (args : (constructor h s x).evaluate = some v)
    (get : IntrinsicOwn.Reads w.heap r.ctor ConstructorRealm.protoKey
      (.object (r.prototype h.family)))
    (made : w.create (fun _ => r.prototype h.family) v = some (i,t))
    (calls : Calls S) :
    NewRequired.invoke h.family (some r.ctor) ((x.args.expand s).map Atom.raw)
      w (init calls) = some (.normal i,t) := by
  have raw := converted (xs := x.args.expand s) (TemporalConstruct.valid args).1
  rw [NewRequired.constructs,init,raw]
  change (constructor h s x).evaluate.bind _ = _
  rw [args]
  exact installed get made calls

theorem concrete {ctor proto : ObjectId} (calls : Calls S)
    (get : IntrinsicOwn.Reads w.heap ctor ConstructorRealm.protoKey (.object proto))
    (ok : install calls w ctor v = some (.normal i,t)) :
    w.create (fun _ => proto) v = some (i,t) := by
  have hit := ConstructorRealm.own_object (op := ops calls) (fallback := fun _ => 0)
    (i := ctor) (j := proto) (h := w.heap) (t := w.heap) (get calls)
  rw [install,hit] at ok
  change (w.create (fun _ => proto) v).bind _ = _ at ok
  cases made : w.create (fun _ => proto) v with
  | none => rw [made] at ok; cases ok
  | some pair =>
    obtain ⟨j,u⟩ := pair
    rw [made] at ok
    cases ok
    rfl

theorem actual (ok : Constructed strict r s h x e w i v t) :
    (constructor h s x).evaluate = some v ∧ w.create (fun _ => r.prototype h.family) v =
      some (i,t) := by
  have raw := converted (xs:=x.args.expand s) ok.numbers.1
  have entered := ok.actual TemporalWorld.refuse
  rw [NewRequired.constructs,init,raw] at entered
  change (constructor h s x).evaluate.bind _ = _ at entered
  cases parsed : (constructor h s x).evaluate with
  | none => rw [parsed] at entered; cases entered
  | some y =>
    rw [parsed] at entered
    have allocated := concrete (v:=y) TemporalWorld.refuse ok.prototype entered
    have run : Runs TemporalWorld.system
        (TemporalFields.create (fun _ => r.prototype h.family) y) w i t :=
      Runs.action_iff.mpr allocated
    have created := (TemporalFields.create_iff.mp run).2
    have eq := Option.some.inj (created.2.2.2.1.symm.trans ok.created.2.2.2.1)
    cases eq
    exact ⟨rfl,allocated⟩

end JsProof.Test262.TemporalParametersComposition
