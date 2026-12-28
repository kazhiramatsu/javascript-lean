import Test262TryLoopTrace
import ObjectCompoundProperty
import ObjectArrayCreate
import Test262Assert

/-!
Translate the empty array's ordinary read of x and subsequent read on undefined to a real TypeError. The projected error identity is private to the single catch. The state records catch execution and attempted execution of unreachable expressions. Evaluation and completion values are distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCompletion
open GeneratorMeta (V ascii unpack repack)
open JsProof.Values (Datum)

def hooks : Objects.Compound.Property.Hooks Unit :=
  ⟨⟨0,fun _ => none,fun s _ _ => s⟩,fun _ _ _ s => (.typeError,s),fun _ _ => none⟩

def base : Objects.Heap Unit := ⟨[{}, {prototype := some 0}],()⟩
def array := Objects.Arrays.build (some 1) 0 []
def h := (base.allocate array).2
def xKey := Objects.Value.primitive (.text (ascii "x"))
def read (s : Objects.Heap Unit) (v : V) := Objects.Compound.Property.read hooks s (v,xKey)

def twice : Option (Objects.Outcome Unit (Objects.Compound.Property.Location × V)) := do
  let obj ← Objects.Arrays.literal (some 1) []
  let (i,s) := base.allocate obj
  let (.normal (_,v),t) ← read s (.object i) | none
  read t v

theorem fails :
    Objects.Arrays.literal (some 1) [] = some array ∧
    Objects.Compound.Property.Read hooks h (.object 2,xKey)
      (.normal ((.object 2,.string (ascii "x")),.undef),h) ∧
    Objects.Compound.Property.Read hooks h (.undef,xKey) (.typeError,h) ∧
    twice = some (.typeError,h) :=
  ⟨rfl,Objects.Compound.Property.read_iff.mp rfl,Objects.Compound.Property.read_iff.mp rfl,rfl⟩

structure State where
  caught : Bool := false
  deadRan : Bool := false

abbrev Action := TryFlow.Action State V

/-- A StatementList only reaches its next item after normal completion.
    Its previous value can fill a missing slot left by that next item. -/
def sequence (a b : Action) : Action := fun s => do
  let (r,t) ← a s
  match r with
  | .normal slot =>
    let (out,w) ← b t
    match slot with
    | none => pure (out,w)
    | some v => pure (out.fill v,w)
  | _ => pure (r,t)

theorem abrupt_skips {a : Action} {r s t} (hit : a s = some (r,t))
    (no : r.normalExit = false) (b : Action) : sequence a b s = some (r,t) := by
  unfold sequence
  rw [hit]
  cases r <;> first | rfl | cases no

inductive Attempt where
  | data (v : Datum)
  | invalidAccess
  deriving Lean.ToExpr

def Attempt.catches : Attempt → Bool
  | .data _ => false
  | .invalidAccess => true

def attempt : Attempt → Action
  | .data v => TryFlow.value (.primitive v)
  | .invalidAccess => fun s => do
    let (.typeError,_) ← twice | none
    pure (.thrown (.object 3),s)

def handler (v : Datum) : TryFlow.Handler State V := fun _ s =>
  some (.normal (some (.primitive v)),{s with caught := true})

inductive Transfer where
  | stop | next
  deriving Lean.ToExpr

def Transfer.raw : Transfer → Option V → TryFlow.Result V
  | .stop => .stop none
  | .next => .next none

def Transfer.confirms : Transfer → Nat
  | .stop => 1
  | .next => 2

def jump (k : Transfer) : Action := fun s => some (k.raw none,s)

/-- This expression is syntactically present. The trace marks its
    evaluation so that a successful statement proves it was skipped. -/
def dead (v : Datum) : Action := fun s => some (.normal (some (.primitive v)),{s with deadRan := true})

structure Script where
  lead : Datum
  prior : Datum
  body : Attempt
  rescue : Datum
  carry : Option Datum
  transfer : Transfer
  unreachable : Datum
  trailing : Option Datum
  deriving Lean.ToExpr

def beforeJump (slot : Option Datum) (k : Transfer) :=
  match slot with
  | none => jump k
  | some v => sequence (TryFlow.value (.primitive v)) (jump k)

def Script.cleanup (p : Script) := sequence (beforeJump p.carry p.transfer) (dead p.unreachable)

theorem jumps (p : Script) (s : State) :
    p.cleanup s = some (p.transfer.raw (p.carry.map Objects.Value.primitive),s) := by
  apply abrupt_skips
  · cases p with
    | mk lead prior body rescue carry transfer unreachable trailing =>
      cases carry <;> cases transfer <;> rfl
  · cases p.transfer <;> rfl

end JsProof.Test262.TryCompletion
