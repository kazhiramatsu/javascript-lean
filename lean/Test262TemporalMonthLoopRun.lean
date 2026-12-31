import Test262TemporalMonthLoopTrace

/-!
A successful range check justifies the numeric comparisons, updates and stopping test. Preserve a predicate on the surrounding bindings through every iteration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthLoop
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Host Start)
open TemporalDay (Extension)
open TemporalMove (Context State make)
open TemporalLex (take)
open GeneratorMeta (V key)
open TopLevel (Env)
open CountedLoop (checks Increment value)
open TemporalChain (Global Write)
variable {S : Type} {r : Host} {p : Program} {fn i : ObjectId} {v : DateValue}
  {w t z : World S} {a b d : Calendars} {e f g : Env} {strict : Bool} {y m : Nat}
variable {s u : Frame S} {k : Key} {body : Action S} {keep : Frame S → Prop}
  {test : Nat → Bool} {stop count : Nat}

theorem Assigned.same (h : Assigned strict s k i u) :
    Extension s.world s.calendar u.world u.calendar := by
  rw [h.heap,h.calendar]
  exact TemporalDay.same (World.unchanged _) _

theorem trace (ok : Closed strict r fn p k test keep body) (mem : k ∈ names)
    (stable : Stable strict k keep) (small : stop ≤ 2^53) (checked : checks test i count = true)
    (bound : i + count = stop) (ready : Ready r fn p s) (pin : keep s)
    (read : Counter strict s k i) :
    ∃ z, Trace strict k stop body i s z ∧ Ready r fn p z ∧ keep z ∧ Counter strict z k stop ∧
      Extension s.world s.calendar z.world z.calendar := by
  induction count generalizing s i with
  | zero =>
    have eq : i = stop := bound
    subst i
    have endAt : CountedLoop.compare stop stop = false := by
      rw [CountedLoop.compare,Number.natural_lt small small,decide_eq_false (Nat.lt_irrefl _)]
    exact ⟨s,.done read endAt,ready,pin,read,TemporalDay.same (World.unchanged _) _⟩
  | succ n ih =>
    rw [checks,Bool.and_eq_true] at checked
    rw [Nat.add_succ,← Nat.succ_add] at bound
    have lt : i < stop := bound ▸ Nat.le_add_right (i+1) n
    have fit := Nat.le_trans (Nat.succ_le_of_lt lt) small
    have cmp : CountedLoop.compare i stop = true := by
      rw [CountedLoop.compare,Number.natural_lt (Nat.le_trans (Nat.le_succ i) fit) small,
        decide_eq_true lt]
    obtain ⟨t,one,rt,save,current,ex⟩ := ok i s fit checked.1 ready pin read
    obtain ⟨u,write,ru,next⟩ := assign strict (i+1) rt mem
    obtain ⟨z,rest,rz,kept,last,later⟩ := ih checked.2 bound ru (stable write save) next
    exact ⟨z,.more read cmp one current (CountedLoop.exact_increment fit) write rest,
      rz,kept,last,ex.trans (write.same.trans later)⟩

theorem loop (ok : Closed strict r fn p k test keep body) (mem : k ∈ names)
    (stable : Stable strict k keep) (bounds : i ≤ stop) (small : stop ≤ 2^53)
    (checked : checks test i (stop-i) = true) (ready : Ready r fn p s) (pin : keep s) :
    ∃ z, Loop strict k i stop body s z ∧ Ready r fn p z ∧ keep z ∧ Counter strict z k stop ∧
      Extension s.world s.calendar z.world z.calendar := by
  obtain ⟨t,write,rt,read⟩ := assign strict i ready mem
  obtain ⟨z,steps,rz,kept,last,ex⟩ := trace ok mem stable small checked
    (Nat.add_sub_of_le bounds) rt (stable write pin) read
  exact ⟨z,⟨t,write,steps⟩,rz,kept,last,write.same.trans ex⟩

end JsProof.Test262.TemporalMonthLoop
