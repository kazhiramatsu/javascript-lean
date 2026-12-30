import Test262TemporalISOResolutionOptions

/-!
Field reads either stop in preparation or reach options and ISO resolution. Each trial allocates its own objects and catches a fresh exception via the constructor in the same realm. The next trial inherits the whole extended heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalISOResolution
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalPrecision (Pristine)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {i j fn : ObjectId} {q : Trial} {strict reject : Bool}

inductive Failure (w : World S) (f : Family) (q : Trial) (i : ObjectId)
    (id : Option ObjectId) : Fault → Prop where
  | syntaxError : Malformed w i f q.fields → Failure w f q i id .range
  | calendar {fault} : Access w i q.fields (keys f) → Settings w f q.reject id →
      Resolved f q fault → Failure w f q i id fault

theorem failure {id : Option ObjectId} (o : Settings w f q.reject id)
    (node : Stored r q.fields i w) (clean : Clean r w) (ok : accepts f q = true) :
    Failure w f q i id q.expected := by
  rw [accepts,Bool.and_eq_true] at ok
  have result := ok.2
  split at result
  · next bad =>
    rw [of_decide_eq_true result]
    exact .syntaxError (stopped node clean bad)
  · rw [Bool.and_eq_true] at result
    exact .calendar (reads node clean result.1) o (resolved (of_decide_eq_true result.2))

structure Call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (f : Family) (q : Trial) (w u v t : World S) (i : ObjectId) (id : Option ObjectId) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site f).target
  callable : r.calls r.fn = true
  supported : shape f q.fields = true
  input : TemporalTypes.Made r w q.fields i u
  options : OptionsMade r fn u q.reject id v
  fields : Stored r q.fields i v
  failed : Failure v f q i id q.expected
  caught : TemporalTypes.Caught r e v t q.expected
  preserved : Stored r q.fields i t

def Invoke (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (f : Family) (q : Trial) (w t : World S) :=
  ∃ u v i id, Call strict r e fn f q w u v t i id

theorem invoke (strict : Bool) (c : Context r e fn f w) (ok : accepts f q = true) :
    ∃ t, Invoke strict r e fn f q w t ∧ w.extendsHeap t := by
  obtain ⟨i,u,fresh,stored,wu⟩ := TemporalTypes.made r w q.fields
  obtain ⟨id,v,made,uv,read⟩ := options (c.more wu) q.reject
  have wv := World.append wu uv
  have next := c.more wv
  have kept := stored.preserved uv
  have stop := failure read kept next.parent ok
  obtain ⟨t,caught,vt⟩ := TemporalTypes.caught next.realm q.expected
  rw [accepts,Bool.and_eq_true] at ok
  exact ⟨t,⟨u,v,i,id,c.realm.site.resolved strict,c.realm.site.callable,ok.1,fresh,made,kept,
    stop,caught,kept.preserved vt⟩,World.append wv vt⟩

inductive Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (f : Family) : World S → List Trial → World S → Prop where
  | nil {w : World S} : Executed strict r e fn f w [] w
  | cons {w u t : World S} {q : Trial} {qs : List Trial} : Invoke strict r e fn f q w u → Executed strict r e fn f u qs t →
      Executed strict r e fn f w (q::qs) t

def check (p : Program) := !p.trials.isEmpty && p.trials.all (accepts p.family)

def Verified (strict : Bool) (p : Program) :=
  p.trials.isEmpty = false ∧
  ∀ {S : Type} {r e fn} {w : World S}, Context r e fn p.family w →
    ∃ t, Executed strict r e fn p.family w p.trials t ∧ w.extendsHeap t

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1,?_⟩
  intro S r e fn w c
  have all := ok.2
  generalize p.trials = qs at all ⊢
  induction qs generalizing w with
  | nil => exact ⟨_,.nil,World.unchanged _⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    obtain ⟨u,first,wu⟩ := invoke strict c all.1
    obtain ⟨t,more,ut⟩ := ih (c.more wu) all.2
    exact ⟨_,.cons first more,World.append wu ut⟩

theorem realized {p : Program} (v : Verified strict p) :
    ∃ t, Executed strict TemporalDurationReject.Example.realm ⟨8,9⟩ 11
      p.family (initial p.family) p.trials t := by
  obtain ⟨t,h,_⟩ := v.2 (witness p.family)
  exact ⟨t,h⟩

end JsProof.Test262.TemporalISOResolution
