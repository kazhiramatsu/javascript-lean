import JModelJSONEffect
import ObjectJSONSetupLaws

/-!
Choose the replacer before spacing. The length of a replacer array
is sampled once. Subsequent element and box reads use the latest heap
while only the first occurrence of each string key is retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONSelect
open Objects
open JSONSetup (Ops)
open JSONEffect (lift lifted followed chain)
open Values (Text)
open Flow.Linear (effect)
variable {S : Type} (ops : Ops S)

def width : Objects.Value → JSONEffect.Op S Text
  | .object i => JSONEffect.proceed (lift fun h => ops.boxedSpace h i) fun v =>
      .done (.normal (JSONSetup.gap v))
  | v => .done (.normal (JSONSetup.gap v))

def keys (i : ObjectId) : List Nat → List Text → JSONEffect.Op S JSONWrite.Filter
  | [],seen => .done (.normal (.list seen))
  | j::rest,seen =>
    JSONEffect.proceed (lift fun h => ops.writer.getV h (.object i) (Reviver.index j)) fun v =>
      JSONEffect.proceed (lift fun h => JSONSetup.item ops h v) fun key =>
        keys i rest (JSONSetup.remember seen key)

def properties (i : ObjectId) (array : Bool) : JSONEffect.Op S JSONWrite.Filter :=
  if array then
    JSONEffect.proceed (lift fun h => ops.writer.length h i) fun n =>
      keys ops i (List.range n) []
  else .done (.normal .all)

def choose : Objects.Value → JSONEffect.Op S JSONWrite.Filter
  | .object i =>
    if ops.writer.callable i then .done (.normal (.call i))
    else JSONEffect.proceed (lift fun h => ops.writer.isArray h i) (properties ops i)
  | _ => .done (.normal .all)

def configure (replacer space : Objects.Value) : JSONEffect.Op S JSONWrite.Settings :=
  JSONEffect.proceed (choose ops replacer) fun f =>
    JSONEffect.proceed (width ops space) fun pad => .done (.normal ⟨f,pad⟩)

theorem padding (s v) : effect (width ops v) s = JSONSetup.width ops s v := by
  cases v with
  | object =>
    rw [width,followed,lifted,JSONSetup.width]
    exact chain rfl fun _ _ => rfl
  | _ => rfl

theorem read (i xs seen s) :
    effect (keys ops i xs seen) s = JSONSetup.readKeys ops i xs seen s := by
  induction xs generalizing s seen with
  | nil => rfl
  | cons k ks ih =>
    rw [keys,followed,lifted,JSONSetup.readKeys]
    refine chain rfl fun v t => ?_
    rw [followed,lifted]
    exact chain rfl fun _ _ => ih _ _

theorem list (i array s) : effect (properties ops i array) s = JSONSetup.properties ops i array s := by
  cases array
  · rfl
  · unfold properties JSONSetup.properties
    change effect (JSONEffect.proceed _ _) _ = _
    rw [followed,lifted]
    exact chain rfl fun _ _ => read ops _ _ _ _

theorem choice (s v) : effect (choose ops v) s = JSONSetup.choose ops s v := by
  cases v with
  | object i =>
    rw [choose,JSONSetup.choose]
    cases ops.writer.callable i
    · change effect (JSONEffect.proceed _ _) _ = _
      rw [followed,lifted]
      exact chain rfl fun _ _ => list ops _ _ _
    · rfl
  | _ => rfl

theorem settings (s v w) : effect (configure ops v w) s = JSONSetup.plan ops s v w := by
  rw [configure,followed,choice,JSONSetup.plan]
  refine chain rfl fun f h => ?_
  rw [followed,padding]
  exact chain rfl fun _ _ => rfl

theorem configured {s v w out} :
    JSONEffect.Emit (configure ops v w) s out ↔ JSONSetup.Plan ops s v w out := by
  rw [JSONEffect.emitted,settings]
  exact JSONSetup.plan_model s v w out

end JsProof.JSCert.Registered.JSONSelect
