import ObjectResourceDrain
import ObjectResourceUse
import ObjectResourceSuspend

/-!
Ordinary object literals with a single method and the two well-known
keys. Each scope owns at most one disposable value. The receiver,
function and prototype are distinct. The lexical resource list is
private to the scope and can contain a methodless async record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleResource
open Objects Objects.Resources

inductive Mode where
  | sync | adapted | direct
  deriving Repr, DecidableEq

def Mode.kind : Mode → Resources.Kind
  | .sync => .sync
  | _ => .async

def Mode.symbol : Mode → Resources.Kind
  | .direct => .async
  | _ => .sync

def Mode.entry : Mode → Entry
  | .adapted => .wrapped 1 0
  | _ => .use 1 0

def Mode.select : Resources.Kind → Resources.Kind → Option Mode
  | .sync,.sync => some .sync
  | .sync,.async => none
  | .async,.sync => some .adapted
  | .async,.async => some .direct

theorem Mode.selected {k s m} (h : Mode.select k s = some m) :
    m.kind = k ∧ m.symbol = s := by
  cases k <;> cases s <;> cases h <;> exact ⟨rfl,rfl⟩

def ops : Lookup Unit where
  symbol k := if k = .sync then 0 else 1
  call _ _ _ h := (.typeError,h)
  callable _ fn := fn == 1

def literal (s : Resources.Kind) : State Unit where
  nodes := [{prototype := some 2, properties := [(.symbol (ops.symbol s),.data (.object 1) true true true)]},
    {prototype := some 2},{}]
  extra := {store := ()}

theorem hits (s : Resources.Kind) :
    Fetched ops s 0 (literal s) (.normal (some 1),literal s) := by
  apply fetch_iff.mp
  cases s <;> rfl

theorem absent :
    Fetched ops .async 0 (literal .sync) (.normal none,literal .sync) := by
  apply fetch_iff.mp
  rfl

theorem registered (m : Mode) :
    select ops m.kind (.object 0) (literal m.symbol) =
      some (.normal (some m.entry), literal m.symbol) := by
  cases m with
  | sync => exact chosen (hits .sync)
  | direct => exact chosen (hits .async)
  | adapted => exact fallback absent (hits .sync)

theorem wrong_key :
    select ops .sync (.object 0) (literal .async) = some (.typeError,literal .async) := rfl

def call : Invocation := ⟨1,.object 0,[]⟩

def Dispatch (m : Mode) : Prop :=
  match m.kind with
  | .sync => syncCall m.entry = some call
  | .async => next {todo := [m.entry]} = .call call (m = .adapted) {todo := []}

theorem dispatched (m : Mode) : Dispatch m := by
  cases m <;> rfl

theorem returns (m : Mode) (v : Objects.Value) :
    reply (m = .adapted) (.ok v) = .awaitValue (.ok (if m = .adapted then .undef else v)) := by
  cases m <;> rfl

theorem resumed_once (m : Mode) (v : Objects.Value) :
    let (c,h) := continueWith 2 {todo := []} (.ok v) true (literal m.symbol)
    c.hasAwaited = true ∧ next c = .done (.ok .undef) ∧ h = literal m.symbol :=
  ⟨rfl,rfl,rfl⟩

def emptyList : Resources.Kind → List Entry
  | .sync => []
  | .async => [.awaitOnly]

theorem nullish (k : Resources.Kind) (h : State Unit) :
    select ops k (.primitive .null) h = some (.normal (emptyList k).head?,h) ∧
    select ops k .undef h = some (.normal (emptyList k).head?,h) := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem nullish_exit :
    next {todo := emptyList .sync} = .done (.ok .undef) ∧
    next {todo := emptyList .async} = .wait {todo := [],hasAwaited := true} ∧
    next {todo := [],hasAwaited := true} = .done (.ok .undef) := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ModuleResource
