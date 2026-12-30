import Test262TemporalMonthReferenceInterpret

/-!
Fresh month-day values retain their brand, prototype and equal ISO
payloads after both calls. Invalid-code probes use the argument order
of this source and the universal exclusion for each calendar.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthReference
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthReference
open TemporalMonthBound (Mode site)
open TemporalLunarPair (Row Overflow)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (literal LiteralObject allocateError CaughtTrace)
open TemporalLunarPair (Present Stream ArrayLiteral arrayLiteral)

variable {l : Layout} {xs : List Period} {x : Row} {a b : Date} {z : Year}
variable {S : Type} {w t : World S} {r : Realm} {i j : ObjectId}
  {s : Civil.System} {c : Code} {fs : Enumerate.Fields}

def Instance (r : Realm) (t : World S) (i : ObjectId) (a : Date) :=
  t.heap.node i = some {prototype := some (r.prototype .monthDay)} ∧
    t.internal i = some (.monthDay a) ∧ t.slots i .monthDay = true

def From (strict : Bool) (r : Realm) (fs : Enumerate.Fields) (w : World S)
    (a : Date) (i : ObjectId) (t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn site.target ∧
    ∃ u, LiteralObject r w fs u ∧ World.Created u r.prototype (.monthDay a) i t ∧ w.extendsHeap u

theorem make (strict : Bool) (live : Live r site w) (args : TagOrder.ordinary fs)
    (ok : (Payload.monthDay a).valid) :
    ∃ i t, From strict r fs w a i t ∧ Instance r t i a ∧ w.extendsHeap t := by
  obtain ⟨u,bag,e⟩ := literal r w args
  obtain ⟨i,t,_,made⟩ := World.created u r.prototype ok
  have copy := made
  obtain ⟨_,_,node,slot,brand,_,ex⟩ := copy
  exact ⟨i,t,⟨live.resolved strict,u,bag,made,e⟩,⟨node,slot,brand⟩,World.append e ex⟩

def Matched (strict : Bool) (r : Realm) (s : Civil.System) (x : Row) (w : World S)
    (a : Date) (t : World S) :=
  ∃ i j u, From strict r (pairArgs s x false) w a i u ∧
    From strict r (pairArgs s x true) u a j t ∧ i ≠ j ∧
    Instance r t i a ∧ Instance r t j a ∧ t.internal i = t.internal j

theorem matchPair (strict : Bool) (live : Live r site w) (s : Civil.System) (x : Row)
    (ok : (Payload.monthDay a).valid)
    (good : ∀ b, TagOrder.ordinary (pairArgs s x b)) :
    ∃ t, Matched strict r s x w a t ∧ w.extendsHeap t := by
  obtain ⟨i,u,num,left,e⟩ := make strict live (good false) ok
  obtain ⟨j,t,code,right,f⟩ := make strict (live.preserved e) (good true) ok
  have node := f.2 _ _ left.1
  have slot := node.2.trans left.2.1
  have one : Instance r t i a := ⟨node.1,slot,by rw [World.slots,slot]; rfl⟩
  refine ⟨t,⟨i,j,u,num,code,?_,one,right,slot.trans right.2.1.symm⟩,World.append e f⟩
  obtain ⟨_,_,made,kept⟩ := code.2
  intro eq
  have fresh := made.2.1
  rw [← eq,(kept.2 _ _ left.1).1] at fresh
  contradiction

inductive Bad (strict : Bool) (r : Realm) (s : Civil.System) :
    World S → List (Mode × Code) → World S → Prop where
  | done {w : World S} : Bad strict r s w [] w
  | more {w u t : World S} {m : Mode} {c : Code} {xs : List (Mode × Code)} :
    TemporalMonthBound.wellFormed c → MonthBound.Absent s c →
    CaughtTrace strict r w (probeArgs s c) m u → Bad strict r s u xs t →
    Bad strict r s w ((m,c)::xs) t

theorem badCalls {qs : List (Mode × Code)} (strict : Bool) (live : Live r site w)
    (ok : qs.all fun req => TemporalMonthBound.excluded s req.2) :
    ∃ t, Bad strict r s w qs t ∧ w.extendsHeap t := by
  induction qs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons q qs ih =>
    obtain ⟨m,c⟩ := q
    rw [List.all_cons,Bool.and_eq_true] at ok
    have h := ok.1
    rw [TemporalMonthBound.excluded,Bool.and_eq_true,Bool.not_eq_true'] at h
    have args : TagOrder.ordinary (probeArgs s c) :=
      show TagOrder.ordinary (probeArgs .hebrew ⟨1,false⟩) from by decide
    obtain ⟨u,fail,e⟩ := allocateError strict live m args
    obtain ⟨t,rest,f⟩ := ih (live.preserved e) ok.2
    exact ⟨t,.more h.1 (MonthBound.absent h.2) fail rest,World.append e f⟩

end JsProof.Test262.TemporalMonthReference
