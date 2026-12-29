import Test262TemporalBoundaryReadback

/-!
Create the rejection option first, then all the durations and
their array, then the dates and their array. Both arrays and
the rejection option remain present after the nested loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

structure Input (strict : Bool) (r : Host) (pr : Program) (start : World S) (store : Calendars)
    (ds : List (Entry Amount)) (xs : List (Entry Start)) (opt i j : ObjectId)
    (e : Env) (w : World S) (c : Calendars) : Prop where
  option : opt = start.heap.nodes.length
  before : ∃ mid base,
    Literal r (construct strict r) (durationAt r)
      (start.push (TemporalMerge.options r.base) none) store pr.durations ds i mid base ∧
    Literal r (fromDate strict r pr.params opt) (dateAt r pr.params) mid base pr.dates xs j w c
  scope : Scope strict (bindings pr.params opt i j ds xs) e
  optionAt : OptionAt r.base w opt
  tables : Tables r pr ds xs i j w c
  kept : Extension start store w c

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {pr : Program}

theorem input (strict : Bool) (live : Live r pr.params w) (methods : Dense.Methods r w)
    (c : Calendars) (checked : Checked pr) :
    ∃ ds xs opt i j e t b, Input strict r pr w c ds xs opt i j e t b := by
  let opt := w.heap.nodes.length
  let s := w.push (TemporalMerge.options r.base) none
  obtain ⟨_,node,internal,keep⟩ := w.push_state (TemporalMerge.options r.base) none
  have available : Available r pr.params opt s := ⟨live.keep keep,node,internal⟩
  have duration : Total (S:=S) r pr.params opt (construct strict r) (durationAt r) goodDuration :=
    fun _ c _ a ok => constructed strict a.1 c ok
  have date : Total (S:=S) r pr.params opt (fromDate strict r pr.params opt)
      (dateAt r pr.params) (goodStart pr.params) :=
    fun _ c _ a ok => factory strict a.1 c a.2 ok
  obtain ⟨ds,i,mid,base,left⟩ := literal available c (durationStable r) duration
    checked.left checked.durations
  obtain ⟨xs,j,t,b,right⟩ := literal (available.keep left.kept.kept) base (dateStable r _)
    date checked.right checked.dates
  have names := namesOf (pr:=pr) left.inputs right.inputs opt i j
  have fresh := checked.fresh
  have sep := checked.separate
  rw [← names] at fresh sep
  obtain ⟨e,scope⟩ := scope strict fresh sep
  have ext := left.kept.trans right.kept
  have total := (same keep c).trans ext
  exact ⟨ds,xs,opt,i,j,e,t,b,rfl,⟨mid,base,left,right⟩,scope,available.2.keep ext.kept,
    ⟨live.keep total.kept,methods.keep total.kept,left.inputs,right.inputs,
      left.array.keep right.kept.kept,right.array,left.stored.keep (durationStable r) right.kept,
      right.stored⟩,total⟩

structure Execution (strict : Bool) (r : Host) (pr : Program) (start : World S)
    (store : Calendars) (g : Env) (u : World S) (a : Calendars) : Prop where
  trace : ∃ ds xs opt i j e w c,
    Input strict r pr start store ds xs opt i j e w c ∧
    ForOf strict r i (key "duration") (BoundRow strict r pr j xs) ds e w c g u a ∧
    Continued e w c g u a ∧ Tables r pr ds xs i j u a ∧ OptionAt r.base u opt
  kept : Extension start store u a

theorem execution (strict : Bool) (live : Live r pr.params w) (methods : Dense.Methods r w)
    (c : Calendars) (ok : Checked pr) :
    ∃ g u a, Execution strict r pr w c g u a := by
  obtain ⟨ds,xs,opt,i,j,e,t,b,h⟩ := input strict live methods c ok
  obtain ⟨g,u,a,trace,done,tables⟩ := executed strict h.tables ok h.scope.vars
  exact ⟨g,u,a,⟨ds,xs,opt,i,j,e,t,b,h,everyRead trace,done,tables,
    h.optionAt.keep done.kept.kept⟩,h.kept.trans done.kept⟩

end JsProof.Test262.TemporalBoundary
