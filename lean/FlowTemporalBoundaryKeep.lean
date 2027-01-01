import FlowTemporalBoundaryInput

/-!
A frame rule for any checked loop body. Assigning an admitted loop
variable preserves the remaining declarations. Each start and next
extends the heap and leaves both calendar bindings and locals intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Continued)
variable {act : Body α S} {name : Key} {ls : List (Entry α)}

def Respects (act : Body α S) : Prop :=
  ∀ x e w a g t b, TemporalChain.Vars variables e → Pass (act x e g) w a t b →
    Continued e w a g t b

theorem write_keeps {val : V} (vars : TemporalChain.Vars variables e) (ok : name ∈ variables)
    (actual : TemporalChain.Write strict e name val f) : TemporalChain.Vars variables f := by
  obtain ⟨g,known,more⟩ := TemporalChain.write strict val vars ok
  rw [Option.some.inj (actual.assign.symm.trans known.assign)]
  exact more

theorem turns_keeps (ok : name ∈ variables) (body : Respects act)
    (vars : TemporalChain.Vars variables e)
    (run : Pass (turns strict r i name act true k ls e g) w a t b) : Continued e w a g t b := by
  induction ls generalizing k e w a with
  | nil =>
    rw [turns,before_iff,ite_eq_left rfl,stop_iff] at run
    obtain ⟨rfl,done,rfl⟩ := run
    exact ⟨TemporalDay.same done.kept _,rfl,vars⟩
  | cons x ys ih =>
    obtain ⟨m,f,h,u,l,read,assigned,one,later⟩ := turn.mp run
    have middle := body x f m _ h u l (write_keeps vars ok assigned) one
    have last := ih middle.vars later
    exact ⟨(TemporalDay.same read.kept _).trans (middle.kept.trans last.kept),
      last.locals.trans (middle.locals.trans assigned.locals),last.vars⟩

theorem loop_keeps (ok : name ∈ variables) (body : Respects act)
    (vars : TemporalChain.Vars variables e)
    (run : Pass (loop strict r i name act ls e g) w a t b) : Continued e w a g t b := by
  obtain ⟨m,h,first,rest⟩ := seq_iff.mp run
  obtain ⟨opened,rfl⟩ := start_iff.mp first
  have last := turns_keeps ok body vars rest
  exact ⟨(TemporalDay.same opened.kept _).trans last.kept,last.locals,last.vars⟩

theorem dates_keep {span : Entry Amount} : Respects (S:=S) (dates strict r pr span) := by
  intro x e w a g t b _ ran
  obtain ⟨_,_,⟨_,_,op⟩,_⟩ := (dates_iff _ _ _ _ _ _ _).mp ran
  exact ⟨op.kept,op.locals,op.vars⟩

theorem amounts_keep : Respects (S:=S) (amounts strict r pr j xs) := by
  intro span e w a g t b vars ran
  exact loop_keeps (name:=key "start") (.tail _ List.mem_cons_self) dates_keep vars ran

theorem nested_keeps (vars : TemporalChain.Vars variables e)
    (ran : Pass (nested strict r pr i j ds xs e g) w a t b) : Continued e w a g t b :=
  loop_keeps (name:=key "duration") List.mem_cons_self amounts_keep vars ran

end JsProof.Test262.TemporalBoundaryComposition
