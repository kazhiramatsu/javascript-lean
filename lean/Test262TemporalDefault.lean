import Test262TemporalDefaultResult

/-!
A complete run preserves the bindings across every call and
comparison. The result identifiers are allocated in the original
realm and each preceding heap is extended. A concrete realm
witnesses the preconditions in both strict and non-strict code.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

variable {S : Type} {w t : World S} {r : Realm} {i j : ObjectId}
  {s : Source} {strict helper : Bool} {p : Program}

inductive Runs (strict : Bool) (r : Realm) (s : Source) (i j : ObjectId) :
    World S → List Row → World S → Prop where
  | done {w : World S} : Runs strict r s i j w [] w
  | step {w t z u : World S} {row k v n rows} : Run strict r s w i j row k z v n t →
      w.extendsHeap t → Runs strict r s i j t rows u → Runs strict r s i j w (row::rows) u

theorem runs (strict : Bool) (env : Env r s w i j)
    {rows : List Row} (ok : rows.all (correct s) = true) :
    ∃ t, Runs strict r s i j w rows t ∧ Env r s t i j ∧ w.extendsHeap t := by
  induction rows generalizing w with
  | nil => exact ⟨_,.done,env,World.unchanged _⟩
  | cons row rows ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,_,_,_,_,step,wt⟩ := run strict env ok.1
    obtain ⟨_,rest,last,tu⟩ := ih (env.later wt) ok.2
    exact ⟨_,.step step wt rest,last,World.append wt tu⟩

def check (helper : Bool) (p : Program) : Bool :=
  p.site.target.admitted && decide (p.helper = helper) && !p.rows.isEmpty &&
    present (subject p.src) && present p.src.bound && p.rows.all (correct p.src)

structure Checked (helper : Bool) (p : Program) : Prop where
  listed : p.site.target.Listed
  helpers : p.helper = helper
  called : (!p.rows.isEmpty) = true
  first : present (subject p.src) = true
  second : present p.src.bound = true
  rows : p.rows.all (correct p.src) = true

theorem checked (ok : check helper p = true) : Checked helper p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨TemporalBuiltin.listed ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ i j u, Initialized r p.src w i j u ∧ Env r p.src u i j ∧
    Runs strict r p.src i j u p.rows t ∧ Env r p.src t i j ∧ w.extendsHeap t

def Verified (helper strict : Bool) (p : Program) :=
  Checked helper p ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r p.site w → Clean r w → ∃ t, Executed strict r p w t

theorem verified (ok : check helper p = true) (strict : Bool) : Verified helper strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r w live clean
  obtain ⟨_,_,_,initial,env,wu⟩ := setup live clean h.first h.second
  obtain ⟨_,done,last,ut⟩ := runs strict env h.rows
  exact ⟨_,_,_,_,initial,env,done,last,World.append wu ut⟩

theorem nonempty (h : Verified helper strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Clean r w ∧ Executed strict r p w t := by
  have pre := TemporalInvalid.Example.live p.site
  have clean : Clean TemporalInvalid.Example.realm (TemporalInvalid.Example.world p.site) :=
    ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨_,done⟩ := h.2 _ _ _ pre clean
  exact ⟨_,_,_,pre,clean,done⟩

def Pass (helper strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helper strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalDefault
