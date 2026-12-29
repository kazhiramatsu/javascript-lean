import Test262TemporalDayState

/-!
Evaluate declarations and method calls in source order. A test reads
the named active binding. It cannot see a later declaration or a
replacement of a previously initialized constant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalDay
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key str)
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
open TopLevel (Env Cell Goal)

def run (p : Params) (d : Dates) : List Statement → Bool
  | [] => true
  | .create name f :: rest =>
    match createDate p.system p.kind f with
    | none => false
    | some v => run p (bind d (key name) v) rest
  | .test name x :: rest =>
    match d (key name) with
    | none => false
    | some v => x.check p v && run p d rest

inductive Executes (strict : Bool) (r : Host) (p : Params) (opt : ObjectId) :
    Env → World S → Calendars → List Statement → Env → World S → Calendars → Prop where
  | done : Executes strict r p opt e w store [] e w store
  | create {id i v e w t store input rest f u later z}
      (make : Constructed strict r p opt input v e w store i t)
      (init : Initialized (.script strict) e (key id) (.object i) f)
      (tail : Executes strict r p opt f t (put store i p.system) rest z u later) :
      Executes strict r p opt e w store (.create id input :: rest) z u later
  | test {id i v e w t store x next rest u later z}
      (receiver : e.read (.script strict) (key id) = some (.object i))
      (policy : e.read (.script strict) (key "options") = some (.object opt))
      (call : Step r p v i opt w store x t next)
      (tail : Executes strict r p opt e t next rest z u later) :
      Executes strict r p opt e w store (.test id x :: rest) z u later

variable {S : Type} {w : World S} {r : Host} {p : Params} {store : Calendars}
  {opt : ObjectId} {e : Env} {d : Dates} {xs : List Statement}

theorem execute (strict : Bool) (ready : State r p opt d e w store)
    (pending : Pending e (keys xs)) (ok : run p d xs) :
    ∃ f t later dates, Executes strict r p opt e w store xs f t later ∧
      Extension w store t later ∧ State r p opt dates f t later ∧ f.target = e.target := by
  induction xs generalizing e d w store with
  | nil => exact ⟨e,w,store,d,.done,same w.unchanged _,ready,rfl⟩
  | cons x xs ih =>
    cases x with
    | create name input =>
      cases h : createDate p.system p.kind input with
      | none => simp only [run,h] at ok; contradiction
      | some v =>
        simp only [run,h] at ok
        obtain ⟨i,t,made⟩ := construct strict ready h
        change Pending e (key name::keys xs) at pending
        obtain ⟨f,init,next⟩ := pending.start (.script strict) (.object i)
        have mid := (ready.extend made.kept).add init made.fresh
        obtain ⟨z,u,later,dates,tail,ex,last,target⟩ := ih mid next ok
        exact ⟨z,u,later,dates,.create made init tail,made.kept.trans ex,last,target.trans init.target⟩
    | test name x =>
      cases h : d (key name) with
      | none => simp only [run,h] at ok; contradiction
      | some v =>
        simp only [run,h] at ok
        obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨i,b,atI⟩ := ready.date h
        obtain ⟨t,next,call⟩ := step (id := i) (opt := opt) ⟨ready.live,atI,ready.policy⟩ one
        obtain ⟨z,u,later,dates,tail,ex,last,target⟩ := ih (ready.extend call.kept) pending rest
        exact ⟨z,u,later,dates,.test (b.read _).1 (ready.options.read _).1 call tail,
          call.kept.trans ex,last,target⟩

end JsProof.Test262.TemporalDay
