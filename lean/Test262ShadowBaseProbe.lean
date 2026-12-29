import Test262ShadowBaseRealm
import ObjectDefineProperty

/-!
The property helper compares descriptor fields, probes non-enumerability,
writes a distinct test value and attempts deletion after restoring a
successful write. Numbers are restricted to the three arities 0, 1 and 2.
The instance script installs a field twice using ordinary partial descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowBase
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)

structure Spec where
  value : Option V
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def agrees (r : Spec) (v : V) (w : Bool) : Bool :=
  decide (r.writable = w ∧ r.enumerable = false ∧ r.configurable = true) &&
  match r.value with
  | none => true
  | some x => Properties.same x v

def trial : V → Option V
  | .primitive (.number x) =>
    if x = .ofNat 0 then some (num 1)
    else if x = .ofNat 1 then some (num 0)
    else if x = .ofNat 2 then some (num 1)
    else none
  | .primitive (.text s) =>
    if s = ascii "unlikelyValue" then some (str "unlikelyValue2")
    else some (str "unlikelyValue")
  | .object _ => some (str "unlikelyValue")
  | _ => none

def inspect (h : Store) (i : ObjectId) (key : Key) (r : Spec) : Bool :=
  match own h i key with
  | some (.data v w false true) =>
    match trial v with
    | some test => decide (v ≠ test) && agrees r v w
    | none => false
  | _ => false

structure Probed (h : Store) (i : ObjectId) (key : Key) (r : Spec) : Prop where
  slot : ∃ v w test, own h i key = some (hidden v w) ∧ trial v = some test ∧
    v ≠ test ∧ r.writable = w ∧ r.enumerable = false ∧ r.configurable = true ∧
    (∀ x, r.value = some x → x = v) ∧
    ∀ call, ∃ t, Properties.Probed call h i key v test w t

theorem agrees_iff {r : Spec} :
    agrees r v w = true ↔ r.writable = w ∧ r.enumerable = false ∧
      r.configurable = true ∧ ∀ x, r.value = some x → x = v := by
  rw [agrees,Bool.and_eq_true,decide_eq_true_eq]
  cases hit : r.value with
  | none =>
    exact ⟨fun ⟨⟨x,y,z⟩,_⟩ => ⟨x,y,z,fun _ eq => by cases eq⟩,
      fun ⟨x,y,z,_⟩ => ⟨⟨x,y,z⟩,rfl⟩⟩
  | some a =>
    exact ⟨fun ⟨⟨x,y,z⟩,eq⟩ => ⟨x,y,z,fun _ h => (Option.some.inj h).symm.trans
        ((Properties.same_iff _ _).mp eq)⟩,
      fun ⟨x,y,z,p⟩ => ⟨⟨x,y,z⟩,(Properties.same_iff _ _).mpr (p a rfl)⟩⟩

theorem inspect_iff : inspect h i key r = true ↔ Probed h i key r := by
  constructor
  · intro ok
    rw [inspect] at ok
    split at ok
    · rename_i v w hit
      split at ok
      · rename_i test choose
        obtain ⟨ne,m⟩ := Bool.and_eq_true _ _ |>.mp ok
        obtain ⟨pw,pe,pc,pv⟩ := agrees_iff.mp m
        have different := of_decide_eq_true ne
        refine ⟨v,w,test,hit,choose,different,pw,pe,pc,pv,?_⟩
        cases n : h.node i with
        | none => rw [own,n] at hit;cases hit
        | some o =>
          rw [own,n] at hit
          exact fun call => Properties.probed call n hit different
      · cases ok
    · cases ok
  · rintro ⟨v,w,test,hit,choose,different,pw,pe,pc,pv,_⟩
    rw [inspect,hit,hidden]
    dsimp only
    rw [choose]
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true different,
      agrees_iff.mpr ⟨pw,pe,pc,pv⟩⟩

def fresh := (construct realm).1
def initial := (construct realm).2
def foo := varKey "foo"
def setup : Objects.Properties.Fields := {configurable := some true}
def update (s : Text) : Objects.Properties.Fields :=
  { value := some (.primitive (.text s)), writable := some true,
    configurable := some true, enumerable := some false }

def inserted := instanceNode.put foo (hidden .undef false)
def first := initial.setNode fresh inserted
def changed (s : Text) := first.setNode fresh (inserted.put foo (hidden (.primitive (.text s))))

theorem added :
    Born realm fresh initial ∧ instanceNode.extensible = true ∧ instanceNode.own foo = none ∧
    Objects.Properties.Applies .object initial fresh foo setup (.normal (.object fresh),first) ∧
    first.node fresh = some inserted ∧ inserted.own foo = some (hidden .undef false) :=
  ⟨created _,rfl,rfl,Objects.Properties.applyOne_iff.mp rfl,rfl,rfl⟩

theorem replaced (s : Text) :
    Objects.Properties.Applies .object first fresh foo (update s)
      (.normal (.object fresh),changed s) ∧
    own (changed s) fresh foo = some (hidden (.primitive (.text s))) ∧
    validate (changed s) (.object fresh) = true :=
  ⟨Objects.Properties.applyOne_iff.mp rfl,rfl,rfl⟩

end JsProof.Test262.ShadowBase
