import Test262TemporalEndRead

/-!
Each iteration starts at the first day. The result read and the saved
number of days are compared before the rejecting call. Both calls
use the same original receiver and the same computed next day.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalEnd
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key str)
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
open TopLevel (Env Cell Goal)
open TemporalDay (Trial Extension Step)
open CountedLoop (value)

structure Cursor (S : Type) where
  world : World S
  store : Calendars

structure Creation (strict : Bool) (r : Realm) (p : Program) (m i : Nat)
    (v : DateValue) (s t : Cursor S) : Prop where
  lookup : TemporalBuiltin.Resolved strict s.world.heap r.root r.factory p.params.factory
  bag : ∃ j a, Prepared r.base s.world (origin p.params (input p m)) j a ∧
    a.create r.prototype (v.payload p.params.kind) = some (i,t.world) ∧
    World.Created a r.prototype (v.payload p.params.kind) i t.world
  resolved : Resolved ((input p m).prepare p.params.system.eras p.params.kind)
    p.params.system p.params.kind v
  fresh : At r.host p.params v t.world t.store i
  kept : Extension s.world s.store t.world t.store

variable {S : Type} {s t start : Cursor S} {p : Program} {r : Realm}
  {i opt m n : Nat} {v : DateValue}

theorem create (strict : Bool) (valid : Valid r p.params s.world)
    (h : first p m = some v) : ∃ i t, Creation strict r p m i v s t := by
  have built := (Civil.created h).2
  obtain ⟨j,a,args⟩ := prepare valid.live.clean (origin p.params (input p m))
  obtain ⟨id,t,made,new⟩ := World.created a r.prototype built.projection.valid
  have keep := TemporalDay.grow new.2.2.2.2.2.2 s.store p.params.system new.2.1
  exact ⟨id,⟨t,_⟩,valid.live.lookup strict,⟨j,a,args,made,new⟩,built,allocated r.host s.store built new,
    (TemporalDay.same args.kept s.store).trans keep⟩

structure Invariant (r : Realm) (p : Program) (opt : Nat) (start s : Cursor S) : Prop where
  live : Valid r p.params s.world
  policy : OptionAt r.base s.world opt
  extend : Extension start.world start.store s.world s.store

theorem Invariant.keep (inv : Invariant r p opt start s)
    (e : Extension s.world s.store t.world t.store) : Invariant r p opt start t :=
  ⟨inv.live.keep e.kept,inv.policy.keep e.kept,inv.extend.trans e⟩

structure Body (strict : Bool) (r : Realm) (p : Program) (opt m : Nat) (s t : Cursor S) : Prop where
  execute : ∃ i v n a b store,
    Creation strict r p m i v s a ∧ Days r p v i n a.world ∧ CountedLoop.Increment n ∧
    Step r.host p.params v i opt a.world a.store (plain p v n) b store ∧
    ReadBack r p b store i n ∧
    Step r.host p.params v i opt b store (rejected n) t.world t.store ∧
    At r.host p.params v t.world t.store i

theorem closed (strict : Bool) (r : Realm) (p : Program) (opt : Nat) (start : Cursor S) :
    CountedLoop.Closed (Invariant r p opt start) (test p) (Body strict r p opt) := by
  intro m s _ checked ready
  cases h : first p m with
  | none => simp only [test,h] at checked; contradiction
  | some v =>
    cases size : length v with
    | none => simp only [test,h,size] at checked; contradiction
    | some n =>
      simp only [test,h,size] at checked
      obtain ⟨small,trials⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨ok,bad⟩ := Bool.and_eq_true_iff.mp trials
      have hi := (of_decide_eq_true small).2
      have add := CountedLoop.exact_increment (Nat.le_trans (Nat.succ_le_succ hi)
        (by decide : 32 ≤ 2^53))
      obtain ⟨i,a,made⟩ := create (s := s) strict ready.live h
      have mid := ready.keep (t := a) made.kept
      have field := days mid.live made.fresh h size
      obtain ⟨b,store,plainCall⟩ := TemporalDay.step (opt := opt)
        ⟨mid.live.live,made.fresh,mid.policy⟩ ok
      have more := mid.keep (t := ⟨b,store⟩) plainCall.kept
      have read := readBack more.live plainCall
      have before := plainCall.kept.slots made.fresh
      obtain ⟨u,last,reject⟩ := TemporalDay.step (opt := opt)
        ⟨more.live.live,before,more.policy⟩ bad
      exact ⟨⟨u,last⟩,⟨i,v,n,a,b,store,made,field,add,plainCall,read,reject,
        reject.kept.slots before⟩,more.keep reject.kept⟩

end JsProof.Test262.TemporalEnd
