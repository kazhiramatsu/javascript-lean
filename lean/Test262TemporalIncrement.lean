import Test262TemporalIncrementInvoke

/-!
Repeated RangeError assertions execute on one evolving heap. The backward direction excludes a trace for any expression whose actual value is a valid increment. The sample realm witnesses the hypotheses of the universal theorem.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

variable {S : Type} {r : Realm} {w t : World S} {p : Program} {ids : Ids}
  {strict : Bool} {xs : List Expr}

inductive Body (strict : Bool) (r : Realm) (p : Program) (ids : Ids) :
    World S → List Expr → World S → Prop where
  | done {w : World S} : Body strict r p ids w [] w
  | more {e : Expr} {xs : List Expr} {w u t : World S} : Invoke strict r p ids e w u → w.extendsHeap u →
      Body strict r p ids u xs t → Body strict r p ids w (e::xs) t

theorem run (strict : Bool) (pre : Context r w p ids) (ok : Checked p)
    (all : xs.all fails = true) : ∃ t, Body strict r p ids w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons e xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    obtain ⟨u,call,wu⟩ := invoke strict pre ok all.1
    obtain ⟨t,tail,ut⟩ := ih (pre.preserved wu) all.2
    exact ⟨_,.more call wu tail,World.append wu ut⟩

theorem Body.rejects (h : Body strict r p ids w xs t) : xs.all fails = true := by
  induction h with
  | done => rfl
  | more call _ _ ih => rw [List.all_cons,Bool.and_eq_true]; exact ⟨call.fails,ih⟩

theorem trace_iff (strict : Bool) (pre : Context r w p ids) (ok : Checked p) :
    (∃ t, Body strict r p ids w xs t) ↔ xs.all fails = true := by
  constructor
  · rintro ⟨_,body⟩
    exact body.rejects
  · intro all
    obtain ⟨_,body,_⟩ := run strict pre ok all
    exact ⟨_,body⟩

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ ids u, Setup r w p ids u ∧ Context r u p ids ∧
    Body strict r p ids u p.arguments t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r p.site w → Clean r w → ∃ t, Executed strict r p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r w live clean
  obtain ⟨ids,u,initial,context,wu⟩ := setup live clean h
  obtain ⟨_,body,ut⟩ := run strict context h h.bad
  exact ⟨_,ids,u,initial,context,body,World.append wu ut⟩

theorem realized (h : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Clean r w ∧ Executed strict r p w t := by
  have pre := TemporalInvalid.Example.live p.site
  have clean : Clean TemporalInvalid.Example.realm (TemporalInvalid.Example.world p.site) :=
    ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨_,done⟩ := h.2 _ _ _ pre clean
  exact ⟨_,_,_,pre,clean,done⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

theorem Pass.behavior {src} (h : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      (∃ r, ∃ w t : World Unit, Live r p.site w ∧ Clean r w ∧ Executed strict r p w t) ∧
      ∀ e ∈ p.arguments, ∃ x, ValueOf e x ∧ Increment.Evaluates (some x) none ∧
        ∀ n, ¬Increment.Evaluates (some x) (some n) := by
  obtain ⟨ts,p,lexed,parsed,h⟩ := h
  exact ⟨_,_,lexed,parsed,realized h,fun _ mem => h.1.explains mem⟩

end JsProof.Test262.TemporalIncrement
