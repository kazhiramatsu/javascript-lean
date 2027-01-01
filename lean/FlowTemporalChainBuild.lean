import FlowTemporalChainRow

/-!
Construct live instruction traces from the available source data
and arithmetic checks. The current result may change at every step.
The original remains available for all helper comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open TemporalChain (Vars names scope)
open TemporalDay (Extension same)
open TemporalMerge (Live)
variable {ks : List Key}

theorem steps_exact (strict : Bool) (live : Live r p w)
    (base : At r p original w a src) (receiver : At r p v w a id)
    (read : decode p.system p.kind original.place.year (original.payload p.kind) =
      some (original.read p.system p.kind))
    (vars : Vars ks e) (mem : ∀ y ∈ xs, key y.edit.name ∈ ks)
    (ok : TemporalChain.run p (original.read p.system p.kind) v xs) :
    ∃ f t b, Pass (steps strict r p original src xs id v e f) w a t b ∧
      Vars ks f ∧ f.locals = e.locals ∧ Extension w a t b := by
  induction xs generalizing id v e w a with
  | nil =>
    exact ⟨e,w,a,choose_iff.mpr ⟨id,choose_iff.mpr ⟨v,check_iff.mpr ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩⟩⟩,
      vars,rfl,same (World.unchanged _) _⟩
  | cons x xs ih =>
    cases answer : Civil.change v p.system p.kind x.edit.input with
    | none => simp only [TemporalChain.run,answer] at ok; contradiction
    | some c =>
      cases c with
      | typeError => simp only [TemporalChain.run,answer] at ok; contradiction
      | normal out =>
        simp only [TemporalChain.run,answer] at ok
        obtain ⟨hit,later⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨j,t,call,checked⟩ := TemporalChain.applied live receiver answer hit
        obtain ⟨f,set,active⟩ := TemporalChain.write strict (.object j) vars (mem _ (.head _))
        have still := call.kept.slots base
        obtain ⟨g,u,last,tail,final,locs,kept⟩ := ih (live.keep call.kept.kept)
          still call.fresh active (fun y h => mem y (.tail _ h)) later
        obtain ⟨h,more⟩ := choose_iff.mp tail
        obtain ⟨z,done⟩ := choose_iff.mp more
        exact ⟨g,u,last,choose_iff.mpr ⟨h,choose_iff.mpr ⟨z,choose_iff.mpr ⟨j,choose_iff.mpr
          ⟨out,choose_iff.mpr ⟨f,seq_iff.mpr ⟨_,_,step_iff.mpr
            ⟨call,set,still,read,checked,rfl⟩,done⟩⟩⟩⟩⟩⟩,final,locs.trans set.locals,call.kept.trans kept⟩

theorem row_exact (strict : Bool) (name : String) (tableId : ObjectId) (a : Calendars)
    (live : Live r p w) (bag : TemporalChain.Bag r p fields ref w)
    (vars : Vars (names xs) e) (loc : e.locals = (scope p tableId).locals)
    (ok : TemporalChain.checkRow p xs fields) :
    ∃ g t b, Pass (row strict r p xs name ref fields e g) w a t b ∧
      Vars (names xs) g ∧ g.locals = e.locals ∧ Extension w a t b := by
  cases answer : createDate p.system p.kind fields with
  | none => simp only [TemporalChain.checkRow,answer] at ok; contradiction
  | some v =>
    simp only [TemporalChain.checkRow,answer] at ok
    obtain ⟨era,passed⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f,assign,active,sameLocals⟩ := TemporalChain.entry strict name ref vars
    have built := (Civil.created answer).2
    obtain ⟨i,u,made,new⟩ := World.created w r.prototype built.projection.valid
    have keep := TemporalDay.grow new.2.2.2.2.2.2 a p.system new.2.1
    have position := TemporalMerge.allocated r a built new
    have mem : ∀ x ∈ xs, key x.edit.name ∈ names xs :=
      fun _ h => .tail _ (.tail _ (TemporalChain.key_member h))
    obtain ⟨g,t,b,steps,final,locs,ex⟩ :=
      steps_exact strict (live.keep keep.kept) position position built.read.1 active mem passed
    have reads : Reads p fields ref w := by
      apply reads_iff.mpr
      intro part
      have h := TemporalTypes.Stored.read bag live.clean part
      rw [TemporalMerge.lookup] at h
      exact h
    have bind := TemporalChain.bind strict p tableId i (sameLocals.trans loc)
    exact ⟨g,t,b,before_iff.mpr ⟨bag,choose_iff.mpr ⟨f,before_iff.mpr
      ⟨assign_iff.mpr assign,resolve_iff.mpr ⟨live.lookup strict,before_iff.mpr
      ⟨reads,choose_iff.mpr ⟨i,choose_iff.mpr ⟨v,TemporalWith.resolveDate_iff.mpr
      ⟨built,before_iff.mpr ⟨era,seq_iff.mpr ⟨u,_,install_iff.mpr ⟨made,new,rfl⟩,before_iff.mpr
      ⟨position,before_iff.mpr ⟨inCal_iff.mpr bind,steps⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
      final,locs.trans sameLocals,keep.trans ex⟩

end JsProof.Test262.TemporalChainComposition
