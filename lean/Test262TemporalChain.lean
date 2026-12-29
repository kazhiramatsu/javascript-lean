import Test262TemporalChainInput

/-!
Build a table, enumerate its properties and execute the chain for every
entry in order. Both Script modes instantiate one set of var properties.
Every iteration has a new lexical binding for the initial date.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalChain
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str ascii)
open TemporalMerge (Params Expected Calendars Live At put Prepared property origin allocated Observed)
open TemporalDay (Host Extension same grow)

open TopLevel (Env)

inductive Remaining (strict : Bool) (r : Host) (p : Params) (xs : List Assertion)
    (e : Env) (w : World S) (s : Calendars) :
    Option Fields → Option ObjectId → Env → World S → Calendars → Prop where
  | done : Remaining strict r p xs e w s none none e w s
  | last (execution : Row strict r p xs "year1" b f e w s z u later) :
    Remaining strict r p xs e w s (some f) (some b) z u later

structure Verified (strict : Bool) (p : Program) : Prop where
  factory : p.params.factory.Listed
  method : p.params.site.target.Listed
  possible : Live TemporalMerge.Example.realm p.params (TemporalMerge.Example.world p.params)
  execution : ∀ (S : Type) (r : Host) (w : World S) (s : Calendars), Live r p.params w →
    ∃ i a b t e f u next z v last, Input r p w i a b t ∧
      Initialize strict p.params i (scope p.params i) ∧
      Declare strict (scope p.params i) (names p.changes) e ∧
      e.read (.script strict) (key "cases") = some (.object i) ∧
      e.read (.script strict) (key "calendar") = some (str p.params.system.name) ∧
      Row strict r p.params p.changes "year2000" a p.first e t s f u next ∧
      Remaining strict r p.params p.changes f u next p.other b z v last ∧
      Vars (names p.changes) z ∧ z.locals = (scope p.params i).locals ∧ Extension w s v last

def lastOk (p : Params) (xs : List Assertion) (f : Option Fields) :=
  match f with
  | some fields => checkRow p xs fields
  | none => true

theorem remaining {r : Host} {p : Params} {w : World S} {s : Calendars}
    {e : Env} {xs : List Assertion} {input : Option Fields} {b : Option ObjectId}
    (strict : Bool) (i : ObjectId) (live : Live r p w) (stored : Stored r p w input b)
    (vars : Vars (names xs) e) (loc : e.locals = (scope p i).locals)
    (ok : lastOk p xs input = true) :
    ∃ z t last, Remaining strict r p xs e w s input b z t last ∧
      Vars (names xs) z ∧ z.locals = e.locals ∧ Extension w s t last := by
  cases stored with
  | none => exact ⟨e,w,s,.done,vars,rfl,same (World.unchanged _) _⟩
  | some bag =>
    obtain ⟨z,t,last,step,done,locs,kept⟩ := row (s := s) strict "year1" i live bag vars loc ok
    exact ⟨z,t,last,.last step,done,locs,kept⟩

theorem verified {p : Program} (ok : ready p) (strict : Bool) : Verified strict p := by
  obtain ⟨unique,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp valid
  refine ⟨TemporalBuiltin.listed (TemporalMerge.known p.params.kind).1,
    TemporalBuiltin.listed (TemporalMerge.known p.params.kind).2,TemporalMerge.Example.live p.params,?_⟩
  intro S r w s live
  obtain ⟨i,a,b,t,built⟩ := input (prog := p) live
  obtain ⟨e,hoist,vars,locs,_⟩ := declare strict unique rfl (free p.changes p.params i)
  have begin := live.keep built.kept
  obtain ⟨f,u,next,first,more,loc,kept⟩ := row (s := s) strict "year2000" i begin built.first vars locs left
  obtain ⟨z,v,last,rest,done,post,final⟩ := remaining (s := next) strict i (begin.keep kept.kept)
    (built.other.keep kept.kept) more (loc.trans locs) right
  refine ⟨i,a,b,t,e,f,u,next,z,v,last,built,initialized ..,hoist,?_,?_,first,rest,done,
    post.trans (loc.trans locs),(same built.kept s).trans (kept.trans final)⟩
  · simp only [Env.read,locs]; rfl
  · simp only [Env.read,locs]; rfl

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : ready p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalChain
