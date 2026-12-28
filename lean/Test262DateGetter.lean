import Test262DateGetterCheck
import Test262DateInstance

/-!
Run all assertions in one heap. Each new Date allocates a different
instance. Supply an arbitrary clock, with a fresh possible time for each
row. Source and strictness are fixed by the kernel replay.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateGetter
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateRealm (Live Created Resolved)
open DateExpr (Declared declared declare)
open TemporalLex (Tokens lexAll)
variable {S : Type} {r : DateRealm.Realm} {m : Method} {env : DateExpr.Env} {w : World S}

structure Clock where
  millis : Nat → Int
  valid : ∀ k, (Epoch.finite (millis k)).Valid

def Call (env : DateExpr.Env) (now : Int) (r : DateRealm.Realm)
    (w : World S) (q : Row) (t : World S) : Prop :=
  ∃ x e i out, Arguments env now q.arg x ∧ Construct x e ∧ Created r w e i t ∧
    Resolved r q.method t i ∧
    enter t (.object i) [] (getter q.method) = some (.normal out,t) ∧
    ReadUTC q.method e out ∧ Matches out q.expected

inductive Calls (env : DateExpr.Env) (clock : Clock) (r : DateRealm.Realm) :
    Nat → World S → List Row → World S → Prop where
  | nil {a} : Calls env clock r k a [] a
  | cons : Call env (clock.millis k) r a q b → Calls env clock r (k+1) b xs t →
      Calls env clock r k a (q::xs) t

theorem calls (pre : Live r m w) (clock : Clock) (k : Nat) {xs : List Row}
    (ok : xs.all (test env m) = true) : ∃ t, Calls env clock r k w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w k with
  | nil => exact ⟨_,.nil,World.refl _⟩
  | cons q xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨eq,x,e,out,args,built,valid,read,accepted⟩ := tested ok.1 _ (clock.valid k)
    obtain ⟨i,b,fresh⟩ := DateRealm.create pre valid
    have after := pre.preserved fresh.extendsOld
    obtain ⟨t,tail,pres⟩ := ih after (k+1) ok.2
    rw [eq] at after
    obtain ⟨run,projection⟩ := same_heap fresh.holds.slot read
    exact ⟨t,.cons ⟨x,e,i,out,args,built,fresh,DateRealm.resolved after fresh.holds,
      run,projection,accepted⟩ tail,World.append fresh.extendsOld pres⟩

def check (p : Program) : Bool :=
  match declare [] p.decls with
  | none => false
  | some env => (p.first::p.rest).all (test env p.first.method)

def Verified (p : Program) : Prop :=
  ∃ env, Declared [] p.decls env ∧
    ∀ (S : Type) (r : DateRealm.Realm) (w : World S) (clock : Clock),
      Live r p.first.method w →
      ∃ t, Calls env clock r 0 w (p.first::p.rest) t ∧ w.extendsHeap t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases decls : declare [] p.decls with
  | none => rw [check,decls] at ok; cases ok
  | some env =>
    rw [check,decls] at ok
    exact ⟨env,declared decls,fun _ _ _ clock pre => calls pre clock 0 ok⟩

theorem realized {p : Program} (ok : Verified p) (clock : Clock) :
    ∃ env r, ∃ w t : World Unit, Declared [] p.decls env ∧ Live r p.first.method w ∧
      Calls env clock r 0 w (p.first::p.rest) t ∧ w.extendsHeap t := by
  obtain ⟨env,decls,run⟩ := ok
  have live := DateRealm.Example.live p.first.method ()
  obtain ⟨t,result,pres⟩ := run _ _ _ clock live
  exact ⟨env,_,_,t,decls,live,result,pres⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.DateGetter
