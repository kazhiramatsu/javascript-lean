import Test262AnnexDateYearTerms

/-! Follow all allocations, returns and subsequent value reads in
the same extended Date realm. A saved expectation is constructed and
read before the subject is updated. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateYear
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open DateFields (Term)
open DateRealm (Holds Created)
open Objects.Assign (bind_some_iff)

abbrev W := World Unit
variable {w t : W} {i : ObjectId} {e : Epoch}

def Changed (w : W) (i : ObjectId) (e : Epoch) (arg : Year) (x : Epoch) (t : W) :=
  ∃ args y, Supplied arg args y ∧ YearWrite coerce args w i e y x t

theorem changed (pre : Ready w) (obj : Holds table.realm w i e) {arg x}
    (ok : change e arg = some x) :
    Changed w i e arg x (w.put i x) ∧ Ready (w.put i x) ∧
      Holds table.realm (w.put i x) i x := by
  obtain ⟨y,h,eq⟩ := bind_some_iff.mp ok
  obtain ⟨args,terms,cv⟩ := supplied h w
  obtain ⟨write,after,held⟩ := year_write pre obj cv pre obj.node eq
  exact ⟨⟨args,y,terms,write⟩,after,held⟩

inductive Performed (w : W) (i : ObjectId) (e : Epoch) : Operation → W → Prop where
  | get : YearRead w i e y → k.HoldsAt y → Performed w i e (.get k) w
  | result : Changed w i e arg x u → a.HoldsAt x → ValueRead u i x →
      b.HoldsAt x → Performed w i e (.result arg a b) u
  | full : Changed w i e arg x u →
      DateTable.Read table u i (.get false .fullYear) x y → k.HoldsAt y →
      Performed w i e (.full arg k) u
  | saved : Built xs expected → Created table.realm w expected j u →
      ValueRead u j expected → Changed u i e arg x v →
      (DateFields.result x).sameValue (DateFields.result expected) = a →
      ValueRead v i x → (DateFields.result x).sameValue (DateFields.result expected) = b →
      Performed w i e (.saved xs arg a b) v

theorem performed (pre : Ready w) (obj : Holds table.realm w i e)
    {op} (ok : perform e op = some true) : ∃ t, Performed w i e op t ∧ Ready t := by
  cases op with
  | get k =>
    obtain ⟨x,run,h⟩ := bind_some_iff.mp ok
    exact ⟨_,.get (year_read pre obj run) (compared (Option.some.inj h)),pre⟩
  | result arg a b =>
    obtain ⟨x,run,h⟩ := bind_some_iff.mp ok
    obtain ⟨a',b'⟩ := Bool.and_eq_true_iff.mp (Option.some.inj h)
    obtain ⟨write,after,held⟩ := changed pre obj run
    exact ⟨_,.result write (compared a') (value_read after held) (compared b'),after⟩
  | full arg k =>
    obtain ⟨x,run,h⟩ := bind_some_iff.mp ok
    obtain ⟨y,read,a⟩ := bind_some_iff.mp h
    obtain ⟨write,after,held⟩ := changed pre obj run
    exact ⟨_,.full write (DateTable.read after.base held read)
      (compared (Option.some.inj a)),after⟩
  | saved xs arg a b =>
    obtain ⟨expected,h,r⟩ := bind_some_iff.mp ok
    obtain ⟨x,run,eq⟩ := bind_some_iff.mp r
    obtain ⟨a',b'⟩ := Bool.and_eq_true_iff.mp (Option.some.inj eq)
    obtain ⟨j,u,build,created,ready'⟩ := start pre h
    obtain ⟨write,after,held⟩ := changed ready' (keep obj created.extendsOld) run
    exact ⟨_,.saved build created (value_read ready' created.holds) write
      (of_decide_eq_true a') (value_read after held) (of_decide_eq_true b'),after⟩

inductive Sequence : W → Program → W → Prop where
  | nil {a} : Sequence a [] a
  | next {a b c d : W} {row : Row} : Built row.init e' → Created table.realm a e' j b →
      Performed b j e' row.op c → Sequence c tail d → Sequence a (row::tail) d

def Verified (p : Program) : Prop :=
  ∀ w : W, Ready w → ∃ t, Sequence w p t ∧ Ready t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  induction p with
  | nil => exact fun w pre => ⟨w,.nil,pre⟩
  | cons row xs ih =>
    intro w pre
    obtain ⟨h,tail⟩ := Bool.and_eq_true_iff.mp ok
    change row.run.getD false = true at h
    have run : row.run = some true := by
      cases hr : row.run with
      | none => rw [hr] at h; cases h
      | some v => rw [hr] at h; exact congrArg some h
    obtain ⟨e,init,step⟩ := bind_some_iff.mp run
    obtain ⟨i,b,h,create,ready'⟩ := start pre init
    obtain ⟨c,op,pres⟩ := performed ready' create.holds step
    obtain ⟨d,rest,after⟩ := ih tail c pres
    exact ⟨d,.next h create op rest,after⟩

theorem realized {p : Program} (ok : check p = true) :
    ∃ t, Sequence (initial ()) p t ∧ Ready t :=
  verified ok _ (ready ())

end JsProof.Test262.AnnexDateYear
