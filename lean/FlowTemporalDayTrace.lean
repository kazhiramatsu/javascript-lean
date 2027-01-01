import FlowTemporalDaySeries

/-!
A constructive run from a source-level date table. The table is
updated on const initialization and retained across assertions. It
provides the receiver to arithmetic without choosing a new witness
from the heap at each assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayComposition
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
open TemporalDay (Dates Statement Trial Extension)
variable {d : Dates} {ctx : TemporalDay.Program} {x : Trial} {xs ys : List Statement}
  {name : String}

open TemporalDay (Pending keys same)

abbrev Image (S : Type) := Dates × Env × World S × Calendars

def history (r : TemporalMerge.Realm) (p : Params) :
    Dates → Env → World S → Calendars → List Statement → Option (Image S)
  | d,e,w,a,[] => some (d,e,w,a)
  | d,e,w,a,.create name fields::xs => do
    let (i,v,t,b) ← TemporalWith.fromFields r p fields w a
    let f ← e.initialize (key name) (.object i)
    history r p (TemporalDay.bind d (key name) v) f t b xs
  | d,e,w,a,.test name x::xs => do
    let v ← d (key name)
    let (t,b) ← invoke r p v x w a
    history r p d e t b xs

theorem history_exact (strict : Bool) (ready : TemporalDay.State r p opt d e w a)
    (pending : Pending e (keys xs)) (ok : TemporalDay.run p d xs) :
    ∃ dates f t b, history r p d e w a xs = some (dates,f,t,b) ∧
      Pass (steps strict r p opt e xs f) w a t b ∧ Extension w a t b ∧
      TemporalDay.State r p opt dates f t b ∧ f.target = e.target := by
  induction xs generalizing e d w a with
  | nil => exact ⟨d,e,w,a,rfl,check_iff.mpr ⟨rfl,rfl,rfl⟩,same w.unchanged _,ready,rfl⟩
  | cons s xs ih =>
    cases s with
    | create name input =>
      cases h : createDate p.system p.kind input with
      | none => simp only [TemporalDay.run,h] at ok; contradiction
      | some v =>
        simp only [TemporalDay.run,h] at ok
        obtain ⟨i,t,made⟩ := TemporalDay.construct strict ready h
        change Pending e (key name::keys xs) at pending
        obtain ⟨f,init,next⟩ := pending.start (.script strict) (.object i)
        have mid := (ready.extend made.kept).add init made.fresh
        have alloc := construct_iff.mpr ⟨made,rfl⟩
        obtain ⟨dates,z,u,b,out,tail,ex,last,target⟩ := ih mid next ok
        refine ⟨dates,z,u,b,?_,choose_iff.mpr ⟨f,seq_iff.mpr ⟨_,_,
          create_iff.mpr ⟨_,_,made,rfl,init⟩,tail⟩⟩,made.kept.trans ex,last,target.trans init.target⟩
        rw [history]
        exact Assign.bind_some_iff.mpr ⟨_,create_image alloc,Assign.bind_some_iff.mpr ⟨_,init.init,out⟩⟩
    | test name x =>
      cases h : d (key name) with
      | none => simp only [TemporalDay.run,h] at ok; contradiction
      | some v =>
        simp only [TemporalDay.run,h] at ok
        obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨i,bound,atI⟩ := ready.date h
        obtain ⟨t,next,call⟩ := TemporalDay.step (id := i) (opt := opt) ⟨ready.live,atI,ready.policy⟩ one
        obtain ⟨dates,z,u,b,out,tail,ex,last,target⟩ := ih (ready.extend call.kept) pending rest
        refine ⟨dates,z,u,b,?_,choose_iff.mpr ⟨e,seq_iff.mpr ⟨_,_,
          test_iff.mpr ⟨_,_,(bound.read _).1,(ready.options.read _).1,call,rfl⟩,tail⟩⟩,
          call.kept.trans ex,last,target⟩
        rw [history]
        exact Assign.bind_some_iff.mpr ⟨_,h,Assign.bind_some_iff.mpr
          ⟨_,invoke_image (step_iff.mpr call),out⟩⟩

end JsProof.Test262.TemporalDayComposition
