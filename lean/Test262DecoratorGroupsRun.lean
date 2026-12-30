import Test262DecoratorGroupsTrace
import Test262DecoratorGroupsRead

/-!
Ordinary method installation, field initialization and scope exit.
The only nonempty completion value available in this fragment is the
strict directive expression. Unsupported dynamic behavior stays outside
Option and never counts as a JavaScript exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Objects
open JsProof.Values (Datum Text)
open Classes (Store)

def leave (w : World) : World := {w with owner := none}

/-- Instance fields and accessor backing storage are deferred. The
    static public field alone becomes an own data property now. -/
def finish (f : Frame) (w : World) : Option World :=
  match f.pending with
  | .field => (w.install f.outer.ctor (key "field") (.fresh (.primitive .undef))).map leave
  | _ => some (leave w)

theorem static_defined {f w t} (field : f.pending = Deferred.field)
    (ok : finish f w = some t) :
    ClassDefinition.Defined w.heap f.outer.ctor (key "field")
      (.data (.primitive .undef) true true true) t.heap := by
  unfold finish at ok
  rw [field] at ok
  cases h : w.install f.outer.ctor (key "field") (.fresh (.primitive .undef)) with
  | none => rw [h] at ok; cases ok
  | some u => rw [h] at ok; cases ok; exact installed (t := u) h

theorem leaves_private {f w t} (ok : finish f w = some t) : t.owner = none := by
  unfold finish at ok
  cases d : f.pending with
  | none | accessors => rw [d] at ok; cases ok; rfl
  | field =>
    rw [d] at ok
    cases h : w.install f.outer.ctor (key "field") (.fresh (.primitive .undef)) with
    | none => rw [h] at ok; cases ok
    | some u => rw [h] at ok; cases ok; rfl

structure ResultState where
  frame : Frame
  history : List Call
  state : World

/-- A var initializer exposes C on the global object. A lexical class
    declaration exposes only the global binding. D is inaccessible once
    the static block exits. The empty completion preserves a directive. -/
def ResultState.globalC (r : ResultState) : Option ObjectId :=
  if r.frame.asVar then some r.frame.outer.ctor else none

def ScriptValue (strict : Bool) : Datum :=
  if strict then .text ((bytes "use strict").map Char.toNat) else .undef

def execute (p : Program) : Option ResultState := do
  let (frame,w) ← prepare p
  let (history,t) ← process frame.outer w frame.batches
  let v ← finish frame t
  some ⟨frame,history,v⟩

def Executed (p : Program) (r : ResultState) : Prop :=
  ∃ w t, Prepared p r.frame w ∧ Processed r.frame.outer w r.frame.batches r.history t ∧
    finish r.frame t = some r.state

theorem execute_iff {p r} : execute p = some r ↔ Executed p r := by
  constructor
  · intro ok
    unfold execute at ok
    obtain ⟨⟨frame,w⟩,prep,k⟩ := bind_some.mp ok
    obtain ⟨⟨history,t⟩,ops,last⟩ := bind_some.mp k
    obtain ⟨v,done',eq⟩ := bind_some.mp last
    cases eq
    exact ⟨w,t,prepare_iff.mp prep,process_iff.mp ops,done'⟩
  · obtain ⟨f,history,v⟩ := r
    rintro ⟨w,t,prep,steps,last⟩
    unfold execute
    exact bind_some.mpr ⟨_,prep.run,bind_some.mpr ⟨_,steps.run,bind_some.mpr ⟨_,last,rfl⟩⟩⟩

theorem Executed.trace (ok : Executed p r) :
    r.history.map expressionOf = p.applications ∧ r.state.owner = none := by
  obtain ⟨_,_,prep,run,done'⟩ := ok
  exact ⟨prep.sequence run,leaves_private done'⟩

theorem Executed.unique (left : Executed p r) (right : Executed p s) : r = s :=
  Option.some.inj ((execute_iff.mpr left).symm.trans (execute_iff.mpr right))

inductive Completion where
  | syntaxError
  | normal (value : Datum) (result : ResultState)

def scriptRun (strict exemptOuterList : Bool) (p : Program) : Option Completion :=
  if p.error strict exemptOuterList then some .syntaxError
  else (execute p).map (Completion.normal (ScriptValue strict))

theorem script_ok {p strict exempt r} (clear : p.error strict exempt = false)
    (h : Executed p r) :
    scriptRun strict exempt p = some (.normal (ScriptValue strict) r) := by
  unfold scriptRun
  rw [clear,execute_iff.mpr h]
  rfl

theorem early {p strict exempt} (error : p.error strict exempt = true) :
    scriptRun strict exempt p = some .syntaxError := by
  unfold scriptRun
  rw [error]
  rfl


theorem read_pure (h : Store) (r : Objects.Value) (d : Option Descriptor) :
    (readDescriptor absent h r d).2 = h := by
  cases d with
  | none => rfl
  | some desc =>
    cases desc with
    | data => rfl
    | accessor g _ _ _ => cases g <;> rfl

theorem member_state {h id n f} (ok : memberRead h id n = some f) :
    Get absent h id (.string n.units) (.object id) h.nodes.length (.normal (.object f),h) := by
  obtain ⟨t,step⟩ := member_read ok
  have same : t = h := by
    have eq := get_iff.mp step
    unfold Objects.get at eq
    cases e : search h id (.string n.units) h.nodes.length with
    | none => rw [e] at eq; cases eq
    | some hit =>
      rw [e] at eq
      have read : readDescriptor absent h (.object id) (hit.map Found.descriptor) =
          (.normal (.object f),t) := Option.some.inj eq
      have result := read_pure h (.object id) (hit.map Found.descriptor)
      rw [read] at result
      exact result
  subst t
  exact step

end JsProof.Test262.DecoratorGroups
