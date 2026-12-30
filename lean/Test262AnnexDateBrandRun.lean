import Test262AnnexDateRealm
import Test262DateBrandCalls

/-! RequireInternalSlot precedes any numeric conversion in both web
methods. The entire list of attempts runs in one growing realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateBrand
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)

structure Row where
  receiver : DateBrand.Receiver
  arguments : List V
  typeError : Bool
  deriving Lean.ToExpr

structure Program where
  method : Entry
  kind : Values.Text
  rows : List Row
  deriving Lean.ToExpr

def Captured (w : World Nat) (m : Entry) (kind : Values.Text) : Prop :=
  Reads w.heap table.realm.ctor (key "prototype") (.object table.realm.proto) ∧
  Reads w.heap table.realm.proto (key m.name) (.object m.id) ∧
  IntrinsicType.typeOf table.realm.calls (.object m.id) = .primitive (.text kind)

variable {w t : World Nat}

theorem captured (pr : Ready w) (m : Entry) : Captured w m (ascii "function") := by
  refine ⟨HasSlot.read pr.base.base.ctor,HasSlot.read (pr.slot m),?_⟩
  rw [IntrinsicType.typeOf,callable]
  rfl

def Loaded (w : World Nat) (m : Entry) : Prop :=
  DateRealm.Loaded {table.realm with fn := m.id} w

theorem loaded (pr : Ready w) (m : Entry) : Loaded w m := by
  obtain ⟨_,node,slot⟩ := pr.base.base.inherited
  exact ⟨pr.base.base.invocable,fun _ =>
    ⟨_,Search.parent (pr.fn m) rfl rfl (.own node slot),.data⟩⟩

inductive Attempts (m : Entry) : World Nat → List Row → World Nat → Prop where
  | nil {a} : Attempts m a [] a
  | next : Loaded a m →
      DateBrand.Evaluated table.realm a (.symbol 0) x.receiver self b →
      DateBrand.Rejected b self x.arguments → x.typeError = true →
      DateRealm.Caught table.realm b c → Attempts m c xs d → Attempts m a (x::xs) d

theorem attempts (m : Entry) (xs : List Row) (pr : Ready w)
    (ok : xs.all Row.typeError = true) : ∃ t, Attempts m w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.nil,World.refl w⟩
  | cons x xs ih =>
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨self,b,ev,ext,missing⟩ := DateBrand.evaluated table.realm x.receiver
      (show DateBrand.Bare w (.symbol 0) from .symbol)
    obtain ⟨c,caught,more⟩ := DateRealm.caught (pr.preserved ext).base.base
    have pres := World.append ext more
    obtain ⟨t,steps,tail⟩ := ih (pr.preserved pres) rest
    exact ⟨t,.next (loaded pr m) ev (fun _ => (rejected_iff x.arguments).mpr missing)
      hit caught steps,World.append pres tail⟩

def check (p : Program) :=
  decide (p.kind = ascii "function") && p.rows.all Row.typeError

def Verified (p : Program) : Prop :=
  ∀ w : World Nat, Ready w → Captured w p.method p.kind ∧
    ∃ t, Attempts p.method w p.rows t ∧ w.extendsHeap t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨ty,rows⟩ := Bool.and_eq_true_iff.mp ok
  intro w pr
  refine ⟨?_,attempts p.method _ pr rows⟩
  rw [of_decide_eq_true ty]
  exact captured pr _

theorem realized {p : Program} (ok : check p = true) :
    Captured (initial 0) p.method p.kind ∧
      ∃ t, Attempts p.method (initial 0) p.rows t ∧ (initial 0).extendsHeap t :=
  verified ok _ (ready 0)

end JsProof.Test262.AnnexDateBrand
