import Test262DateInstantEdgeDuration

/-! Declaration evaluation allocates in source order. Each lexical
binding keeps the same object id across every subsequent extension. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateInstantEdge
open Objects Objects.Temporal
open TemporalDurationString (Epoch Stored Make)
open DateInstant (Good Extends Store)
open GeneratorMeta (key V)
open Values (Number Text)
set_option exponentiation.threshold 4096

inductive Init where
  | date (ms : Int)
  | instant (ns : Int)
  | duration (ns : Int)
  deriving Lean.ToExpr

def Init.payload : Init → Payload
  | .date n => .instant (Dates.Instant.ns n)
  | .instant n => .instant n
  | .duration n => .duration (InstantShift.duration n)

def Init.usable : Init → Bool
  | .date n => decide (-Dates.limit ≤ n ∧ n ≤ Dates.limit)
  | .instant n => validInstant n
  | .duration n => decide (n.natAbs ≤ 2^53) && (InstantShift.duration n).valid

inductive Constructed (s : Store) : Init → ObjectId → Store → Prop where
  | date {m : Store} :
      Dates.fromNumber (.ofInt n) = some (.finite n) →
      DateRealm.Created DateInstantRealm.realm s.dates (.finite n) i m.dates →
      m.time.internal i = none → DateInstant.Returned m i (Dates.Instant.ns n) j t →
      Constructed s (.date n) j t
  | instant : IntrinsicOwn.Reads s.time.heap 12 (key "Instant") (.object 13) →
      family.calls 13 = true → IntrinsicOwn.Reads s.time.heap 13 (key "prototype") (.object 14) →
      Created s (.instant n) i t → Constructed s (.instant n) i t
  | duration : FromBag s n i t → Constructed s (.duration n) i t

variable {s t u : Store} {x : Init}

theorem construct (live : Active s) (ok : x.usable = true) :
    ∃ i t, Constructed s x i t ∧ Holds t i x.payload ∧ Extends s t := by
  cases x with
  | date n =>
    have good : (Dates.Epoch.finite n).Valid :=
      of_decide_eq_true (p := -Dates.limit ≤ n ∧ n ≤ Dates.limit) ok
    obtain ⟨i,m,made,clear,ext⟩ := DateInstant.fresh live.good good
    obtain ⟨j,t,r,post⟩ := DateInstant.returned (live.keep ext).good made.holds
    have h := TemporalDurationString.stored r.made.created
    exact ⟨j,t,.date (Dates.from_exact (Dates.Instant.safe good)) made clear r,
      ⟨h.valid,h.slot,h.node⟩,ext.trans post⟩
  | instant n =>
    obtain ⟨i,t,h⟩ := allocate s (x:=.instant n) ok
    obtain ⟨_,node,own⟩ := live.good.clock.live.second
    exact ⟨i,t,.instant (fun _ => ⟨_,Search.own live.root rfl,.data⟩) rfl
      (fun _ => ⟨_,Search.own node own,.data⟩) h,h.holds,h.preserves⟩
  | duration n =>
    obtain ⟨safe,valid⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨i,t,h,holds,ext⟩ := fromBag live (of_decide_eq_true safe) valid
    exact ⟨i,t,.duration h,holds,ext⟩

abbrev Decls := List (String × Init)
abbrev Ids := String → ObjectId

def lookup (k : String) : Decls → Option Init
  | [] => none
  | (name,d)::ds => if k = name then some d else lookup k ds

def push (name : String) (i : ObjectId) (ids : Ids) : Ids :=
  fun k => if k = name then i else ids k

def Bindings (s : Store) (ds : Decls) (ids : Ids) :=
  ∀ k v, lookup k ds = some v → Holds s (ids k) v.payload

variable {ds : Decls} {ids : Ids}

theorem Bindings.keep (h : Bindings s ds ids) (ext : Extends s t) : Bindings t ds ids :=
  fun k v found => kept (h k v found) ext

theorem Bindings.cons (h : Bindings s ds ids) {i : ObjectId} (name : String)
    (held : Holds s i x.payload) : Bindings s ((name,x)::ds) (push name i ids) := by
  intro k v found
  unfold push
  rw [lookup] at found
  split
  · next yes =>
    rw [ite_eq_left yes] at found
    cases found
    exact held
  · next no =>
    rw [ite_eq_right no] at found
    exact h k v found

def allUsable : Decls → Bool
  | [] => true
  | (_,d)::ds => d.usable && allUsable ds

inductive Initialized : Store → Decls → Ids → Store → Prop where
  | done {s : Store} : Initialized s [] (fun _ => 0) s
  | next {s t : Store} {x : Init} {ds : Decls} {ids : Ids} : Constructed s x i m → Initialized m ds ids t →
      Initialized s ((name,x)::ds) (push name i ids) t

theorem instantiated (live : Active s) (ok : allUsable ds = true) :
    ∃ ids t, Initialized s ds ids t ∧ Bindings t ds ids ∧ Extends s t := by
  induction ds generalizing s with
  | nil =>
    exact ⟨_,s,.done,(fun _ _ h => nomatch h),⟨⟨rfl,fun _ _ h => ⟨h,rfl⟩⟩,
      ⟨rfl,fun _ _ h => ⟨h,rfl⟩⟩⟩⟩
  | cons b ds ih =>
    obtain ⟨name,d⟩ := b
    obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨i,m,made,held,ext⟩ := construct live ok
    obtain ⟨ids,t,seq,bound,post⟩ := ih (live.keep ext) rest
    exact ⟨_,t,.next made seq,bound.cons name (kept held post),ext.trans post⟩

end JsProof.Test262.DateInstantEdge
