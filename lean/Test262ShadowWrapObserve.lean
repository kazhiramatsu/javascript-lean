import Test262ShadowWrapTarget
import Test262ShadowWrapProxy

/-!
Metadata probes observe an ordinary data property on the wrapper.
Every non-empty probe sequence must use exactly the authenticated
helper profile and check the getter's receiver, arguments and count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowWrap
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str)
open Objects.BoundProperties (info lengthKey nameKey)
open Objects.BoundMetadata (SetInfo setInfo lengthValue)

def trial (v : V) :=
  if v = .primitive (.number .posInfinity) then some (num 0)
  else ShadowBase.trial v

structure Request where
  field : Field
  value : V
  deriving Repr, Lean.ToExpr

def wantEvents : Edit → List Event
  | .getter .. => [⟨getter,.object target,[]⟩]
  | _ => []

def probe (t : Store) (i : ObjectId) (q : Request) : Bool :=
  match t.node i,trial q.value with
  | some o,some test =>
    decide (o.prototype = some proto ∧ o.own q.field.key = some (info q.value) ∧ test ≠ q.value)
  | _,_ => false

def Probed (t : Store) (i : ObjectId) (q : Request) :=
  ∃ o test, t.node i = some o ∧ trial q.value = some test ∧
    o.prototype = some proto ∧ o.own q.field.key = some (info q.value) ∧ test ≠ q.value ∧
    ∀ call, ∃ u, Properties.Probed call t i q.field.key q.value test false u

theorem probe_iff : probe t i q = true ↔ Probed t i q := by
  constructor
  · intro ok
    rw [probe] at ok
    split at ok
    · rename_i o test hit choose
      obtain ⟨p,d,ne⟩ := of_decide_eq_true ok
      exact ⟨o,test,hit,choose,p,d,ne,fun call => Properties.probed call hit d (Ne.symm ne)⟩
    · cases ok
  · rintro ⟨o,test,hit,choose,p,d,ne,_⟩
    rw [probe,hit,choose];exact decide_eq_true ⟨p,d,ne⟩

inductive Claim where
  | check (edit : Edit) (request : Request)
  | getterError (field : Field)
  | revoked
  | trapped
  | after
  deriving Repr, Lean.ToExpr

def Claim.helper : Claim → Bool
  | .check .. => true
  | _ => false

def normal (e : Edit) (q : Request) : Bool :=
  match execute e with
  | some (.normal id,t) => decide (t.extra = wantEvents e) && probe t id q
  | _ => false

def Normal (e : Edit) (q : Request) :=
  ∃ id t, Executed e (.normal id,t) ∧ t.extra = wantEvents e ∧ Probed t id q

theorem normal_iff : normal e q = true ↔ Normal e q := by
  constructor
  · intro ok
    rw [normal] at ok
    split at ok
    · rename_i i t done
      rw [Bool.and_eq_true,decide_eq_true_eq,probe_iff] at ok
      exact ⟨i,t,execute_iff.mp done,ok⟩
    · cases ok
  · rintro ⟨i,t,done,s,read⟩
    rw [normal,execute_iff.mpr done]
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true s,probe_iff.mpr read⟩

def Thrown (k : Field) :=
  ∃ t, Executed (.getter k none) (.typeError,t) ∧ t.extra = [⟨getter,.object target,[]⟩]

theorem emitted (k : Field) : Thrown k := by
  cases k <;> exact ⟨_,execute_iff.mp rfl,rfl⟩

def Claim.ok : Claim → Bool
  | .check e q => normal e q
  | _ => true

def Claim.Evidence : Claim → Prop
  | .check e q => Normal e q
  | .getterError f => Thrown f
  | .revoked =>
    Proxies.own Proxy.hooks Proxy.hidden ProxyForward.innerId lengthKey =
      some (.typeError,Proxy.hidden) ∧ Proxy.cross Proxy.dead = some (.typeError,Proxy.hidden)
  | .trapped =>
    Proxies.own Proxy.hooks Proxy.phase ProxyForward.innerId lengthKey =
      some (.throwValue (.object Proxy.raised.1),Proxy.raised.2) ∧
    Proxy.cross Proxy.installed = some (.typeError,Proxy.raised.2)
  | .after =>
    Proxy.cross Proxy.start = some (.normal Proxy.wrapperId,Proxy.late) ∧
    (∀ n, Proxies.Forward.call ProxyRevoke.machine (n+1)
      (Proxies.Forward.Revocation.revoke Proxy.late).2 ProxyForward.innerId .undef [] =
      some (.typeError,(Proxies.Forward.Revocation.revoke Proxy.late).2))

theorem evidence_iff {c : Claim} : c.ok = true ↔ c.Evidence := by
  cases c with
  | check => exact normal_iff
  | getterError => exact ⟨fun _ => emitted _,fun _ => rfl⟩
  | revoked => exact ⟨fun _ => Proxy.before.2,fun _ => rfl⟩
  | trapped => exact ⟨fun _ => Proxy.descriptor_trap.2.2,fun _ => rfl⟩
  | after => exact ⟨fun _ => ⟨Proxy.lifecycle.2.1,fun n => (Proxy.after .undef [] n).2⟩,fun _ => rfl⟩

structure Program where
  kind : Text
  rows : List Claim
  deriving Repr, Lean.ToExpr

def approved (helper : Bool) (p : Program) :=
  decide (p.kind = ascii "function" ∧ p.rows.isEmpty = false) &&
    p.rows.all (fun c => decide (c.helper = helper) && c.ok)

inductive Sequence (helper : Bool) : List Claim → Prop where
  | nil : Sequence helper []
  | cons : c.helper = helper → Claim.Evidence c → Sequence helper cs → Sequence helper (c::cs)

theorem sequence_iff (cs : List Claim) :
    cs.all (fun c => decide (c.helper = helper) && c.ok) = true ↔ Sequence helper cs := by
  induction cs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,evidence_iff,ih]
    exact ⟨fun ⟨⟨m,p⟩,xs⟩ => .cons m p xs,fun h => by cases h with
      | cons m p xs => exact ⟨⟨m,p⟩,xs⟩⟩

def Observed (helper : Bool) (p : Program) :=
  (p.kind = ascii "function" ∧ p.rows.isEmpty = false) ∧
  ShadowBase.Born ShadowBase.realm ShadowBase.fresh ShadowBase.initial ∧
  ShadowEval.Identifies false .typeError ∧ Sequence helper p.rows

theorem approved_iff : approved helper p = true ↔ Observed helper p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,sequence_iff]
  exact ⟨fun ok => ⟨ok.1,ShadowBase.created _,ShadowEval.identifies _ _,ok.2⟩,
    fun ok => ⟨ok.1,ok.2.2.2⟩⟩

end JsProof.Test262.ShadowWrap
