import Test262BufferMetaProbe

/-!
Script completions include the return value of the last helper call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferMeta
open JsProof.Values JsProof.Objects
open GeneratorMeta

inductive Program where
  | borrow
  | getterName (q : Expected)
  | ctorName (literal : Text) (q : Expected)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .borrow => false
  | _ => true

structure Result where
  value : V
  last : World

def withReceiver : ObjectId × World :=
  (initial false).fresh .plain { prototype := some objectProto }

def run (_strict : Bool) : Program → Option Result
  | .borrow => do
    let (f,t) ← accessor withReceiver.2
    let (v,r) ← dispatch t f (.object withReceiver.1)
    guard (Properties.same v (.object withReceiver.1))
    return ⟨.undef,r⟩
  | .getterName q => do
    let (f,t) ← accessor (initial true)
    return ⟨flag true,← inspect t f q⟩
  | .ctorName x q => do
    let (.normal value,h) ← Objects.get invoke (initial true).heap ctor (key "name")
      (.object ctor) 1 | none
    guard (Properties.same value (.primitive (.text x)))
    return ⟨flag true,← inspect {initial true with heap := h} ctor q⟩

inductive Runs (_strict : Bool) : Program → Result → Prop where
  | borrow : accessor withReceiver.2 = some (f,t) →
    dispatch t f (.object withReceiver.1) = some (v,r) →
    Properties.same v (.object withReceiver.1) = true →
    Runs _strict .borrow ⟨.undef,r⟩
  | getterName : accessor (initial true) = some (f,t) → Inspected t f q r →
    Runs _strict (.getterName q) ⟨flag true,r⟩
  | ctorName : Get invoke (initial true).heap ctor (key "name") (.object ctor) 1 (.normal value,h) →
    Properties.same value (.primitive (.text x)) = true →
    Inspected {initial true with heap := h} ctor q r →
    Runs _strict (.ctorName x q) ⟨flag true,r⟩

theorem run_iff {mode p r} : run mode p = some r ↔ Runs mode p r := by
  constructor
  · intro ok
    cases p with
    | borrow =>
      rw [run] at ok
      obtain ⟨⟨f,t⟩,found,ok⟩ := unpack ok
      obtain ⟨⟨v,last⟩,call,ok⟩ := unpack ok
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      exact .borrow found call (guarded same)
    | getterName q =>
      rw [run] at ok
      obtain ⟨⟨f,t⟩,found,ok⟩ := unpack ok
      obtain ⟨last,read,ok⟩ := unpack ok
      cases ok
      exact .getterName found (inspect_iff.mp read)
    | ctorName x q =>
      rw [run] at ok
      obtain ⟨⟨c,h⟩,read,ok⟩ := unpack ok
      cases c with
      | typeError | throwValue => cases ok
      | normal v =>
        obtain ⟨_,same,ok⟩ := unpack ok
        obtain ⟨last,verify,ok⟩ := unpack ok
        cases ok
        exact .ctorName (get_iff.mpr read) (guarded same) (inspect_iff.mp verify)
  · intro ok
    cases ok with
    | borrow found call same =>
      rw [run,found]
      apply repack call
      apply repack (x := ()) _
      · rfl
      · rw [same]; rfl
    | getterName found read =>
      rw [run]
      apply repack found
      exact repack (inspect_iff.mpr read) rfl
    | ctorName read same verify =>
      rw [run]
      apply repack (get_iff.mp read)
      apply repack (x := ()) _
      · exact repack (inspect_iff.mpr verify) rfl
      · rw [same]; rfl

theorem Runs.uniform {mode p r} (h : Runs mode p r) (other : Bool) :
    Runs other p r := by
  have same := run_iff.mpr h
  exact run_iff.mp same

/-- Borrowing allocates an empty object and a distinct descriptor object.
The function lookup and the call leave both objects intact. -/
theorem fresh_borrow (mode : Bool) :
    ∃ t, withReceiver.1 = (initial false).heap.nodes.length ∧
      accessor withReceiver.2 = some (getter,t) ∧ t.heap.nodes.length = withReceiver.1 + 2 ∧
      dispatch t getter (.object withReceiver.1) = some (.object withReceiver.1,t) ∧
      Runs mode .borrow ⟨.undef,t⟩ := by
  let t := (withReceiver.2.fresh .plain
    { prototype := some objectProto
      properties := [(key "get",.fresh (.object getter)),(key "set",.fresh .undef),
        (key "enumerable",.fresh (flag false)),(key "configurable",.fresh (flag true))] }).2
  exact ⟨t,rfl,rfl,rfl,rfl,run_iff.mp rfl⟩

end JsProof.Test262.BufferMeta
