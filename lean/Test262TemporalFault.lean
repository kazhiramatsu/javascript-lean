import Test262TemporalFaultStep

/-!
Every assertion is linked to an actual intrinsic lookup and a fresh
exception in the running heap. Only the calendar and zone inputs in the
grammar are covered. The static error type is not used during resolution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalFault
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Realm Live)
open TemporalTypes (Part Atom)

inductive Runs (strict : Bool) (r : Realm) (p : Params) (x : Option Base) :
    World S → List Trial → World S → Prop where
  | done {w} : Runs strict r p x w [] w
  | more {w a u xs t} (first : Step strict r p x w a u)
      (rest : Runs strict r p x u xs t) : Runs strict r p x w (a::xs) t

variable {S : Type} {w : World S} {r : Realm} {p : Params} {x : Option Base}

theorem run {xs : List Trial} (strict : Bool) (live : Live r p w) (h : shape r p w x)
    (ok : xs.all (fun a => a.accept p (x.map Base.value))) :
    ∃ t, Runs strict r p x w xs t ∧ w.extendsHeap t ∧ shape r p t x := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,w.unchanged,h⟩
  | cons a xs ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,first⟩ := step strict live h one
    obtain ⟨t,rest,ex,last⟩ := ih (live.keep first.kept) (preserve h first.kept) more
    exact ⟨t,.more first rest,World.append first.kept ex,last⟩

inductive Setup (strict : Bool) (global : Object) (r : Realm) (p : Params) (w : World S) :
    Option Input → Option Base → World S → Prop where
  | direct : Setup strict global r p w none none w
  | method {a u} (start : Started strict global r p w a u) :
      Setup strict global r p w (some a.origin) (some a) u

structure Verified (strict : Bool) (q : Program) : Prop where
  factory : q.params.factory.Listed
  method : q.params.site.target.Listed
  possible : Live TemporalMerge.Example.realm q.params (TemporalMerge.Example.world q.params)
  execute : ∀ (T : Type) (r : Realm) (global : Object) (w : World T),
    Live r q.params w → ∃ x u t,
      Setup strict global r q.params w q.initial x u ∧
      Runs strict r q.params x u q.trials t ∧ w.extendsHeap t ∧ shape r q.params t x

theorem verified {q : Program} (ok : check q) (strict : Bool) : Verified strict q := by
  refine ⟨TemporalBuiltin.listed (TemporalMerge.known q.params.kind).1,
    TemporalBuiltin.listed (TemporalMerge.known q.params.kind).2,
    TemporalMerge.Example.live q.params,?_⟩
  intro T r global w live
  unfold check at ok
  cases h : q.initial with
  | none =>
    rw [h] at ok
    obtain ⟨t,steps,ex,last⟩ := run (x := none) strict live trivial (xs := q.trials) ok
    exact ⟨_,_,t,.direct,steps,ex,last⟩
  | some b =>
    rw [h] at ok
    cases built : createDate q.params.system q.params.kind b.fields with
    | none => simp only [built] at ok; contradiction
    | some v =>
      simp only [built] at ok
      obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨id,u,started⟩ := start strict global live built one
      obtain ⟨t,steps,ex,last⟩ := run (x := some ⟨v,b,id⟩) strict (live.keep started.kept)
        started.ready (xs := q.trials) more
      exact ⟨_,_,t,.method started,steps,World.append started.kept ex,last⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts q, LexedWith lexAll strict effective ts ∧ parse ts = some q ∧ Verified strict q

theorem pass {src header body : String} {ts : Tokens} {q : Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some q)
    (ok : check q = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,q,lexedWith lexAll raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalFault
