import Test262IntlGetterRun

/-!
A guarded missing accessor yields undefined and does not touch the heap.
An installed accessor is checked for every compatible initial heap. The
concrete four-object realization witnesses the hypotheses independently
of any host engine.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlGetter
open Objects
open GeneratorMeta (ascii str key num V)
open IntrinsicOwn (HasSlot Reads Fresh Part getOwnDescriptor)

def Skips (strict : Bool) (p : Program) (global : Object) {S : Type}
    (h : Heap S) (i proto : ObjectId) : Prop :=
  getOwnDescriptor h i proto p.attr = some (.normal .undef,h) ∧
    Constant strict global (key "propdesc") .undef ∧ p.form.enters .undef = false

structure Verified (strict : Bool) (p : Program) : Prop where
  registered : p.property ∈ IntlAPI.getters p.family
  guarded : p.property = "caseFirst" → p.form.guarded = true
  expected : p.test.Correct p.property
  installed : ∀ (S : Type) global calls (h : Heap S) gl i g proto,
    Initial p global h gl i g → calls g = true → Executed strict p global calls h gl i g proto
  absent : ∀ (S : Type) global (h : Heap S) i proto o, p.form.guarded = true →
    h.node i = some o → o.own p.attr = none → Skips strict p global h i proto

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨TemporalGetter.member ok.1.1,?_,correct ok.2,?_,?_⟩
  · intro c
    simpa only [c,ite_true] using ok.1.2
  · intro S global calls h gl i g proto init fn
    exact execute (correct ok.2) strict global proto init fn
  · intro S global h i proto o guard node missing
    exact ⟨IntrinsicOwn.missing node missing,constant ..,skipped guard⟩

def initialGlobal (p : Program) : Object :=
  if p.form = .variable then ({} : Object).put (key "desc") (IntrinsicOwn.slot .undef)
  else {}

def functionObject (q : String) : Test → Object
  | .accessor => {}
  | .metadata f _ => ({} : Object).put (f.slot q).key (f.slot q).descriptor

def realm (p : Program) : Heap Unit :=
  ⟨[initialGlobal p,({} : Object).put p.attr (field 2),functionObject p.property p.test,{}],()⟩

theorem initial (p : Program) : Initial p (initialGlobal p) (realm p) 0 1 2 := by
  refine ⟨rfl,⟨_,rfl⟩,by decide,⟨_,rfl,Object.own_put _ _ _⟩,?_,?_,by decide⟩
  · change Required (Heap.mk [_,_,functionObject p.property p.test,_] ()) 2 p.property p.test
    cases p.test with
    | accessor => trivial
    | metadata => exact ⟨_,rfl,Object.own_put _ _ _⟩
  · intro eq
    refine ⟨initialGlobal p,rfl,?_⟩
    rw [initialGlobal,ite_eq_left eq]
    exact Object.own_put _ _ _

theorem realized {p strict} (ok : Verified strict p) :
    Executed strict p (initialGlobal p) (fun i => i == 2) (realm p) 0 1 2 3 :=
  ok.installed _ _ _ _ _ _ _ _ (initial p) rfl

theorem optional {p strict} (ok : Verified strict p) (guard : p.form.guarded = true) :
    Skips strict p {} (Heap.mk [{},{}] ()) 0 1 :=
  ok.absent _ _ _ _ _ {} guard rfl rfl

end JsProof.Test262.IntlGetter
