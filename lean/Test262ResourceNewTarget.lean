import Test262ResourceSubclass

/-! The host bit distinguishes a Script with one createRealm request
from local Scripts. It is checked separately from the assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ResourceNewTarget
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def evaluate (p : Program) : Option World :=
  match p.action with
  | .edits r xs => edits p.k r xs
  | .abrupt n => abrupt p.k n
  | .custom a b => custom p.k a b
  | .derived a b => subclass p.k a b

def Effect (k : Family) (u : World) : Action → Prop
  | .edits remote xs =>
    ∃ f s t, beginEdits k remote = some (f,s) ∧
      defaultProto f.location = (if remote then 41 else 4) ∧ Trace k f xs s t ∧ u = t.heap
  | .custom p q =>
    ∃ t i a g b w h j r,
      Resources.Constructed (Target.ops ⟨15,localRealm,calls k⟩ t) k defaultProto 15 t (.normal i,a) ∧
      publish k i a p = some g ∧ bindCtor k g = some (b,w) ∧
      arguments k w "newTarget" b.id = some h ∧ b.own h = some () ∧
      Resources.Constructed ((b.target k false).ops h) k defaultProto b.id h (.normal j,r) ∧
      publish k j r q = some u
  | .abrupt n =>
    ∃ b h e, beginThrow k = some (b,h) ∧ b.own h = some () ∧
      getter k true h = some (.throwValue (.object e),u) ∧
      Resources.Constructed ((b.target k true).ops h) k defaultProto b.id h (.throwValue (.object e),u) ∧
      Reads k u e "constructor" (.object 34) ∧ Reads k u 2 "calls" (num 1) ∧
      Reads k u 2 "calls" (num n)
  | .derived a b =>
    a = true ∧ b = false ∧
    ∃ sub i j h, derive k = some (sub,i,h) ∧ inheritedMove k = some (sub,i,j,u) ∧
      i ≠ j ∧ h.node j = none ∧ u.node j = some {prototype := some 4} ∧
      u.extra.stacks i = some (k,.disposed) ∧ u.extra.stacks j = some (k,.pending []) ∧
      isInstance k ⟨u,3⟩ "stack2" = some true ∧ testSub k u sub = some false

theorem effect {p u} (ok : evaluate p = some u) : Effect p.k u p.action := by
  obtain ⟨k,a⟩ := p
  cases a with
  | edits r xs => exact edited ok
  | custom p q => exact custom_result ok
  | abrupt n => exact interrupted ok
  | derived a b => exact instances ok

def verify (host : Bool) (p : Program) := decide (host = p.foreign) && (evaluate p).isSome
def Verified (host : Bool) (p : Program) :=
  host = p.foreign ∧ ∃ u, evaluate p = some u ∧ Effect p.k u p.action

theorem verified {host p} : verify host p = true ↔ Verified host p := by
  constructor
  · intro yes
    obtain ⟨same,ok⟩ := Bool.and_eq_true_iff.mp yes
    cases run : evaluate p with
    | none => rw [run] at ok; cases ok
    | some t => exact ⟨of_decide_eq_true same,t,run,effect run⟩
  · rintro ⟨rfl,t,done,_⟩
    rw [verify,done,decide_eq_true rfl]
    rfl

def Accepted (host strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified host p

theorem proved {src header body : String} {ts : Tokens} {p : Program} {host}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify host p = true) (strict : Bool) : Accepted host strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified.mp ok⟩

def check := verify false
def Pass := Accepted false

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  proved (host := false) bind comment tokens parsed ok strict

end JsProof.Test262.ResourceNewTarget
