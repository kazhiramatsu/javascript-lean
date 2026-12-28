import ObjectTemporalBalance

/-!
Recombining the signed components recovers the exact input for
every integer, including negative sub-second differences.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.ISO.Bounds
open Values

private theorem recombine (delta days hours minutes : Int) :
    let x := delta - days * nsPerDay - hours * nsHour - minutes * 60 * nsPerSecond
    let sub := x.tmod nsPerSecond
    let tail := sub.tmod 1000000
    days * nsPerDay + (hours * 3600 + minutes * 60 + x.tdiv nsPerSecond) * nsPerSecond +
      sub.tdiv 1000000 * 1000000 + tail.tdiv 1000 * 1000 + tail.tmod 1000 = delta := by
  intro x sub tail
  have split (u v : Int) : u.tdiv v * v + u.tmod v = u := by
    rw [Int.add_comm,Int.mul_comm,Int.tmod_add_mul_tdiv]
  have undo (u v : Int) : v + (u - v) = u := by rw [Int.add_comm,Int.sub_add_cancel]
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc hours]
  simp only [Int.add_assoc]
  rw [split tail 1000,split sub 1000000,split x nsPerSecond]
  unfold x nsHour
  rw [undo,undo,undo]

theorem decompose_total (unit : Unit) (delta : Int) :
    (decompose unit delta).normalized = delta := by
  unfold decompose
  dsimp only [Duration.normalized]
  apply recombine

theorem balance_total (unit : Unit) (delta : Int) :
    total unit (balance unit delta) = delta := by
  cases unit with
  | year =>
    change delta.tdiv 12 * 12 + delta.tmod 12 = delta
    rw [Int.add_comm,Int.mul_comm,Int.tmod_add_mul_tdiv]
  | day => exact decompose_total .day _
  | hour => exact decompose_total .hour _
  | second => exact decompose_total .second _

def verified (unit : Unit) (delta : Int) : Option Duration :=
  let d := balance unit delta
  if d.valid then some d else none

structure Balanced (unit : Unit) (delta : Int) (d : Duration) : Prop where
  fields : d = balance unit delta
  valid : d.valid = true
  exact : total unit d = delta

theorem balanced_iff {u n d} : verified u n = some d ↔ Balanced u n d := by
  constructor
  · unfold verified
    dsimp only
    split
    · next h => intro hit; cases hit; exact ⟨rfl,h,balance_total u n⟩
    · intro hit; cases hit
  · rintro ⟨rfl,v,_⟩
    simp only [verified,v,ite_true]

theorem Balanced.unique {u n d y} (one : Balanced u n d) (two : Balanced u n y) :
    d = y := one.fields.trans two.fields.symm

theorem Balanced.zero {unit : Unit} (ok : Balanced unit 0 d) : d = {} := by
  rw [ok.fields]
  cases unit <;> rfl

end JsProof.Objects.Temporal.ISO.Bounds
