import Test262AnnexDateThrowEffects

/-! Both attempts use one receiver. The second callback executes in
the state containing the first caught object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateThrow
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open DateRealm (Holds Created)
open DateFailure (Available Harness)
open DateHook (Hook Clean)

structure Program where
  input : Int
  description : Values.Text
  firstUser : Bool
  secondType : Bool
  deriving Lean.ToExpr

def check (p : Program) :=
  decide (Dates.Input.eval (.millis p.input) = some (.finite p.input)) &&
    p.firstUser && p.secondType

def Executed (p : Program) (w : World Nat) (h : Harness) (pool : Symbols.Pool) : Prop :=
  ∃ i a sym after j f b c d,
    Construct (.millis p.input) (.finite p.input) ∧
    Created table.realm w (.finite p.input) i a ∧
    Allocated p.description pool sym after ∧
    DateBrand.Prepared table.realm a true [.object j] b ∧
    Raised h b i j f c ∧ p.firstUser = true ∧ Holds table.realm c i (.finite p.input) ∧
    Denied h c i j sym d ∧ p.secondType = true ∧ Holds table.realm d i (.finite p.input) ∧
    b.extendsHeap d

def Verified (p : Program) : Prop :=
  ∀ w h pool, Ready w → Clean table w → Available h w →
    Symbols.find (localSymbol p.description) pool = none → Executed p w h pool

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨a,second⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨init,first⟩ := Bool.and_eq_true_iff.mp a
  intro w h pool pre clean live free
  obtain ⟨i,u,build,created,ready'⟩ := DateTable.start pre.base (of_decide_eq_true init)
  obtain ⟨j,f,b,prepared,hook,pres,_,obj⟩ :=
    DateHook.prepare ready' (clean.keep created.extendsOld) created.holds
  have ext := World.append created.extendsOld pres
  have earlier := pre.preserved ext
  have event := raised earlier obj (live.keep ext) hook
  have same := keep obj event.retained
  obtain ⟨d,last⟩ := denied h j (Symbols.next pool) (earlier.preserved event.retained) same
  exact ⟨i,u,_,_,j,f,b,_,d,build,created,allocated _ _ free,prepared,event,first,same,
    last,second,keep same last.retained,World.append event.retained last.retained⟩

theorem realized {p : Program} (ok : check p = true) :
    ∃ w h, Ready w ∧ Clean table w ∧ Available h w ∧ Executed p w h [] := by
  obtain ⟨h,t,live,pres⟩ := DateFailure.prepare table (initial 0)
  have clean : Clean table (initial 0) := ⟨{},rfl,rfl,rfl⟩
  have pre := (ready 0).preserved pres
  exact ⟨t,h,pre,clean.keep pres,live,verified ok t h [] pre (clean.keep pres) live rfl⟩

end JsProof.Test262.AnnexDateThrow
