import Test262JSONGetterOrderBuild

/-! Snapshot the ordered key list before any getter can extend the
object. An explicit replacer uses the distinct list established by
JSONSetup. The visits themselves read values from the evolving heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONGetterOrder
open Objects
open Values (Text Number)
open Objects.Assign (bind_some_iff)
open JSONStringRealm (State)
open JSONStringValue (Term)
open JSONDirect (Literal)
open GeneratorMeta (V)
open ModuleJSON (acceptedGuard)

theorem snapshot {s : State} {i o g start frame visit out}
    (node : s.node i = some o)
    (all : frame.settings.filter = JSONWrite.Filter.all)
    (fresh : i ∉ frame.stack) :
    JSONWrite.Container (ops g start).writer visit frame i false s out ↔
    JSONWrite.Gather visit frame i false (JSONReviver.collect o o.ownKeys) s out := by
  have list : (ops g start).writer.keys s i =
      some (.normal (JSONReviver.collect o o.ownKeys),s) :=
    (JSONWriteHeap.keys (source := JSONStringRealm.captured start) node).1
  rw [JSONCallback.enter_fresh fresh,all]
  change Reviver.Through (Reviver.Fact ((ops g start).writer.keys s i)) _ _ ↔ _
  rw [list]
  constructor
  · intro gathered
    cases gathered with
    | error bad | throw bad => cases bad
    | normal eq rest => cases eq;exact rest
  · intro gathered
    exact .normal rfl gathered

theorem filtered {s : State} {i g start frame visit out r space keys}
    (planned : JSONSetup.Plan (ops g start) start r space (.normal frame.settings,s))
    (listed : frame.settings.filter = .list keys)
    (fresh : i ∉ frame.stack) :
    keys.Nodup ∧ (JSONWrite.Container (ops g start).writer visit frame i false s out ↔
      JSONWrite.Gather visit frame i false keys s out) := by
  refine ⟨JSONSetup.configured_keys planned listed,?_⟩
  rw [JSONCallback.enter_fresh fresh,listed]
  constructor
  · intro gathered
    cases gathered with
    | error bad | throw bad => cases bad
    | normal eq rest => cases eq;exact rest
  · intro gathered
    exact .normal rfl gathered

structure Program where
  fields : List (Text × Literal)
  key : Text
  mode : Mode
  effect : Action
  value : Literal
  updates : List Edit
  keys : Option (List Text)
  expected : Text
  calls : Option Nat
  deriving Repr, Lean.ToExpr

def initial := save JSONStringRealm.initial (Number.ofNat 0)

def record (p : Program) : Term :=
  .record (p.fields.map fun pair => (pair.1,.literal pair.2))

def argument : Option (List Text) → Term
  | none => JSONStringValue.undef
  | some keys => .array (keys.map fun k => some (.literal (.plain (.text k))))

def handler (p : Program) (i fn : ObjectId) : Handler := ⟨i,fn,p.effect,p.value⟩

def setup (p : Program) : Option (Handler × State) := do
  let (.object i,s) ← JSONStringValue.evaluate initial (record p) | none
  let (.object fn,t) := JSONStringValue.addFunction s | none
  let (answer,u) ← install t i fn (.string p.key) p.mode
  guard (decide (answer = .normal (.object i)))
  return (handler p i fn,← edits i u p.updates)

def Ready (p : Program) (g : Handler) (t : State) :=
  ∃ i fn u h a, g = handler p i fn ∧
    JSONStringValue.evaluate initial (record p) = some (.object i,u) ∧
    JSONStringValue.addFunction u = (.object fn,h) ∧
    JSONStringRealm.callable h fn = true ∧
    install h i fn (.string p.key) p.mode = some (.normal (.object i),a) ∧
    Steps i a p.updates t

theorem ready {p g t} (ok : setup p = some (g,t)) : Ready p g t := by
  unfold setup at ok
  obtain ⟨⟨v,u⟩,built,ok⟩ := bind_some_iff.mp ok
  cases v with
  | object i =>
    cases made : JSONStringValue.addFunction u with
    | mk fn h =>
      change (do
        let (.object fn,t) := JSONStringValue.addFunction u | none
        let (answer,a) ← install t i fn (.string p.key) p.mode
        guard (decide (answer = Objects.Completion.normal (Objects.Value.object i)))
        return (handler p i fn,← edits i a p.updates)) = some (g,t) at ok
      rw [made] at ok
      cases fn with
      | object id =>
        obtain ⟨⟨answer,a⟩,installed,ok⟩ := bind_some_iff.mp ok
        obtain ⟨_,accepted,ok⟩ := bind_some_iff.mp ok
        obtain ⟨_,changed,last⟩ := bind_some_iff.mp ok
        cases last
        rw [of_decide_eq_true (acceptedGuard accepted)] at installed
        exact ⟨i,id,u,h,a,rfl,built,made,JSONStringValue.function made,installed,steps changed⟩
      | _ => cases ok
  | _ => cases ok

def run (p : Program) : Option State := do
  let (g,s) ← setup p
  let (r,h) ← JSONStringValue.evaluate s (argument p.keys)
  let (answer,t) ← JSONSetup.run (ops g h) 4 0 h (.object g.owner) r .undef
  guard (decide (answer = .normal (some p.expected)))
  return t

def Counted (t : State) (expected : Option Nat) :=
  ∀ n, expected = some n → count t = some (Number.ofNat n)

def checked (t : State) : Option Nat → Bool
  | none => true
  | some n => decide (count t = some (Number.ofNat n))

def check (p : Program) := (run p).any (fun t => checked t p.calls)

def Verified (p : Program) : Prop :=
  ∃ g s r h t, Ready p g s ∧
    JSONStringValue.evaluate s (argument p.keys) = some (r,h) ∧
    JSONSetup.Run (ops g h) 4 0 h (.object g.owner) r .undef (.normal (some p.expected),t) ∧
    Counted t p.calls

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases answer : run p with
  | none => rw [answer] at ok;cases ok
  | some t =>
    rw [answer] at ok
    unfold run at answer
    obtain ⟨⟨g,s⟩,start,ran⟩ := bind_some_iff.mp answer
    obtain ⟨⟨r,h⟩,arg,ran⟩ := bind_some_iff.mp ran
    obtain ⟨⟨value,u⟩,encoded,ran⟩ := bind_some_iff.mp ran
    obtain ⟨_,same,last⟩ := bind_some_iff.mp ran
    cases last
    rw [of_decide_eq_true (acceptedGuard same)] at encoded
    refine ⟨g,s,r,h,_,ready start,arg,JSONSetup.run_iff.mp encoded,?_⟩
    intro n supplied
    rw [supplied] at ok
    exact of_decide_eq_true ok

end JsProof.Test262.JSONGetterOrder
