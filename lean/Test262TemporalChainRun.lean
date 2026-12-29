import Test262TemporalChainScope

/-!
The first call reads the block constant. Each later call receives
the global variable written by its immediate predecessor. Source slot
reads after each call still decode to the initial view.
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

inductive Runs (strict : Bool) (r : Host) (p : Params) (original : DateValue) (source : ObjectId) :
    List Assertion → ObjectId → DateValue → Env → World S → Calendars →
      Env → World S → Calendars → Prop where
  | done : Runs strict r p original source [] i v e w s e w s
  | more {a xs id v e w s j out t f z u later}
      (apply : Applied r p a id v w s j out t)
      (write : Write strict e (key a.edit.name) (.object j) f)
      (retained : At r p original t (put s j p.system) source)
      (read : decode p.system p.kind original.place.year (original.payload p.kind) =
        some (original.read p.system p.kind))
      (checked : Observed (a.expected (original.read p.system p.kind)) p out)
      (tail : Runs strict r p original source xs j out f t (put s j p.system) z u later) :
      Runs strict r p original source (a::xs) id v e w s z u later

variable {S : Type} {p : Params} {w : World S} {r : Host} {e : Env} {ks : List Key}
  {s : Calendars} {id source : ObjectId} {original v : DateValue} {xs : List Assertion}

theorem runs (strict : Bool) (live : Live r p w)
    (base : At r p original w s source) (receiver : At r p v w s id)
    (read : decode p.system p.kind original.place.year (original.payload p.kind) =
      some (original.read p.system p.kind))
    (vars : Vars ks e) (mem : ∀ a ∈ xs, key a.edit.name ∈ ks)
    (ok : run p (original.read p.system p.kind) v xs) :
    ∃ z u later, Runs strict r p original source xs id v e w s z u later ∧
      Vars ks z ∧ z.locals = e.locals ∧ Extension w s u later := by
  induction xs generalizing id v e w s with
  | nil => exact ⟨e,w,s,.done,vars,rfl,same (World.unchanged _) _⟩
  | cons a xs ih =>
    cases answer : Civil.change v p.system p.kind a.edit.input with
    | none => simp only [run,answer] at ok; contradiction
    | some c =>
      cases c with
      | typeError => simp only [run,answer] at ok; contradiction
      | normal out =>
        simp only [run,answer] at ok
        obtain ⟨hit,later⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨j,t,call,checked⟩ := applied live receiver answer hit
        obtain ⟨f,set,active⟩ := write strict (.object j) vars (mem _ (.head _))
        have still := call.kept.slots base
        obtain ⟨z,u,last,tail,final,locs,kept⟩ := ih (live.keep call.kept.kept)
          still call.fresh active (fun x h => mem x (.tail _ h)) later
        exact ⟨z,u,last,.more call set still read checked tail,final,locs.trans set.locals,
          call.kept.trans kept⟩

end JsProof.Test262.TemporalChain
