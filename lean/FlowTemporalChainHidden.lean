import FlowTemporalChainProjection

/-!
A precise boundary for uniqueness. All accepted complete traces
agree on globals, the object heap and calendars. Symbol supply is
neither observed nor fixed by Object.entries. Retag that single
allocation, then replay both years to witness the difference.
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

open TemporalMerge (Live)

theorem determined (one : Pass (run strict r ctx f) w a t b)
    (two : Pass (run strict r ctx g) w a u l) :
    f = g ∧ t.heap = u.heap ∧ b = l := by
  obtain ⟨_,left,heap,_⟩ := projection one
  obtain ⟨_,right,same,_⟩ := projection two
  obtain ⟨env,out⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans right))
  obtain ⟨world,cal⟩ := Prod.mk.inj out
  exact ⟨env,heap.trans ((congrArg World.heap world).trans same.symm),cal⟩

def retag (w : World S) (n : SymbolId) := {w with symbol := n}

theorem input_retag (ok : TemporalChain.Input r ctx w i id extra t) (n : SymbolId) :
    TemporalChain.Input r ctx w i id extra (retag t n) := by
  obtain ⟨⟨v,u,z,bag,second,idx,made,events⟩,table,first,other,keep⟩ := ok
  have unchanged : t.extendsHeap (retag t n) := ⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩
  exact ⟨⟨v,u,z,bag,second,idx,made,transport events rfl⟩,table,first,
    other.keep unchanged,World.append keep unchanged⟩

theorem run_at_symbol (strict : Bool) (ok : TemporalChain.ready ctx) (live : Live r ctx.params w)
    (a : Calendars) (n : SymbolId) :
    ∃ f t b, Pass (run strict r ctx f) w a t b ∧ t.symbol = n := by
  obtain ⟨unique,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,id,h,u,_,_,defaultRun⟩ := input_exact live a
  have built := input_retag (input_iff.mp defaultRun).1 n
  obtain ⟨e,header,vars,locs⟩ := header_exact (ctx:=ctx) strict i unique
  obtain ⟨f,t,b,ran,post,locals,ext⟩ := rows_exact strict a (live.keep built.kept)
    built.first built.other vars locs valid
  obtain ⟨_,_,_,sym,_⟩ := transfer_rows ran (u:=retag u n) rfl
  exact ⟨f,t,b,split_run.mpr ⟨i,id,h,e,retag u n,input_iff.mpr ⟨built,rfl⟩,header,ran,
    post,locals,(TemporalDay.same built.kept a).trans ext⟩,sym⟩

theorem variation (ok : TemporalChain.ready ctx) (live : Live r ctx.params w)
    (one : Pass (run strict r ctx f) w a t b) :
    ∃ u, Pass (run strict r ctx f) w a u b ∧ t.heap = u.heap ∧ u ≠ t := by
  obtain ⟨g,u,l,two,sym⟩ := run_at_symbol strict ok live a (t.symbol + 1)
  obtain ⟨rfl,heap,rfl⟩ := determined one two
  exact ⟨u,two,heap,fun eq =>
    Nat.succ_ne_self _ (sym.symm.trans (congrArg World.symbol eq))⟩

theorem canonical_symbol (ok : Pass (run strict r ctx f true) w a t b) : t.symbol = w.symbol := by
  obtain ⟨m,check,_,same⟩ := projection (accepted ok)
  have eq := Option.some.inj ((canonical_image ok).symm.trans check)
  cases eq
  exact same

end JsProof.Test262.TemporalChainComposition
