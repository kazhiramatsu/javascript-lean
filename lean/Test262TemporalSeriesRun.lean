import Test262TemporalSeriesLoop

/-!
Keep object slots, Script bindings and uninitialized declarations across
loop boundaries. Only Script-level declarations extend the outer map.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalSeries
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str)
open TopLevel (Env)
open TemporalMerge (Params Calendars Live At Ready put)
open TemporalDay (Statement State Dates Trial Step Host Extension same)

open TemporalDay (Pending bind Constructed Initialized construct step)

def keys : List Action → List Key
  | [] => []
  | .plain (.create name _) :: xs => key name :: keys xs
  | _ :: xs => keys xs

def run (p : Params) (d : Dates) : List Action → Bool
  | [] => true
  | .plain (.create name f) :: rest =>
    match createDate p.system p.kind f with
    | none => false
    | some v => run p (bind d (key name) v) rest
  | .plain (.test name x) :: rest =>
    match d (key name) with
    | none => false
    | some v => x.check p v && run p d rest

  | .loop l :: rest => l.check p d && run p d rest

inductive Executes (strict : Bool) (r : Host) (p : Params) (opt : ObjectId) :
    Env → World S → Calendars → List Action → Env → World S → Calendars → Prop where
  | done : Executes strict r p opt e w store [] e w store
  | create {id i v e w t store input rest f u later z}
      (make : Constructed strict r p opt input v e w store i t)
      (init : Initialized (.script strict) e (key id) (.object i) f)
      (tail : Executes strict r p opt f t (put store i p.system) rest z u later) :
      Executes strict r p opt e w store (.plain (.create id input) :: rest) z u later
  | test {id i v e w t store x next rest u later z}
      (receiver : e.read (.script strict) (key id) = some (.object i))
      (policy : e.read (.script strict) (key "options") = some (.object opt))
      (call : Step r p v i opt w store x t next)
      (tail : Executes strict r p opt e t next rest z u later) :
      Executes strict r p opt e w store (.plain (.test id x) :: rest) z u later

  | loop {e w store l t next rest u later z}
      (part : Iterated strict r p l opt e w store t next)
      (tail : Executes strict r p opt e t next rest z u later) :
      Executes strict r p opt e w store (.loop l :: rest) z u later

variable {S : Type} {w : World S} {r : Host} {p : Params} {store : Calendars}
  {opt : ObjectId} {e : Env} {d : Dates} {xs : List Action}

theorem execute (strict : Bool) (ready : State r p opt d e w store)
    (pending : Pending e (keys xs)) (ok : run p d xs) :
    ∃ f t later dates, Executes strict r p opt e w store xs f t later ∧
      Extension w store t later ∧ State r p opt dates f t later ∧ f.target = e.target := by
  induction xs generalizing e d w store with
  | nil => exact ⟨e,w,store,d,.done,same w.unchanged _,ready,rfl⟩
  | cons x xs ih =>
    cases x with
    | loop l =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨t,next,part,kept⟩ := iterate strict ready one
      obtain ⟨z,u,later,dates,tail,ex,last,target⟩ := ih (ready.extend kept) pending rest
      exact ⟨z,u,later,dates,.loop part tail,kept.trans ex,last,target⟩
    | plain s =>
      cases s with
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

end JsProof.Test262.TemporalSeries
