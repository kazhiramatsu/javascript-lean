import JModelCommands
import JModelAsyncMachine
import Test262Unicode

/-!
The environment is observable between declarations. Class creation first
reserves a lexical binding, then initializes it. Private names keep the
constructor identity without evaluating field initializers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.UnicodeEnv
open Test262 Unicode Values Objects Objects.TopLevel Flow.Linear
open AsyncMachine (Ends modify modify_iff)
variable {h z : TopLevel.Env} {xs : List Text} {strict : Bool} {ctor : ObjectId}

def declare (strict : Bool) (h : TopLevel.Env) (name : Text) :=
  h.declare (.script strict) (.string name) .variable

theorem declarations :
    Commands.Trace (declare strict) h xs z ↔ variables strict h xs = some z := by
  unfold Commands.Trace Commands.block
  rw [Flow.VM.execution_iff]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty,variables]
    exact ⟨congrArg some,Option.some.inj⟩
  | cons x more ih =>
    rw [Flow.Series.cons,variables]
    constructor
    · rintro ⟨u,head,tail⟩
      have first := Commands.action_iff.mp head
      unfold declare at first
      rw [first]
      exact ih.mp tail
    · intro ok
      cases hit : h.declare (.script strict) (.string x) .variable with
      | none => rw [hit] at ok; cases ok
      | some u =>
        rw [hit] at ok
        exact ⟨u,Commands.action_iff.mpr hit,ih.mpr ok⟩

def Created (strict : Bool) (h : TopLevel.Env) (xs : List Text) (z : TopLevel.Env) :=
  Commands.Trace (declare strict) h xs z ∧ z.locals = h.locals ∧
  z.target.prototype = h.target.prototype ∧
  (∀ n ∈ xs, z.target.own (.string n) = some (varProperty .undef) ∧
    z.read (.script strict) (.string n) = some .undef) ∧
  ∀ k, (∀ n ∈ xs, k ≠ .string n) → z.target.own k = h.target.own k

theorem variables_iff : Installed strict h xs z ↔ Created strict h xs z := by
  constructor
  · exact fun a => ⟨declarations.mpr a.evaluated,a.locals,a.parent,a.created,a.untouched⟩
  · rintro ⟨trace,locals,proto,bound,old⟩
    exact ⟨declarations.mp trace,locals,proto,bound,old⟩

def makeClass (strict : Bool) (ctor : ObjectId) (xs : List Text) : Code TopLevel.Env Definition :=
  (AsyncMachine.modify (fun s : TopLevel.Env => s.declare (.script strict) classKey .mutable)).bind fun _ =>
  (AsyncMachine.modify (fun s : TopLevel.Env => s.initialize classKey (.object ctor))).bind fun _ =>
  .read fun s => .done ⟨s,ctor,fields ctor xs⟩

theorem class_steps {d : Definition} :
    Ends (makeClass strict ctor xs) h d z ↔
    ∃ t, h.declare (.script strict) classKey .mutable = some t ∧
      t.initialize classKey (.object ctor) = some z ∧ d = ⟨z,ctor,fields ctor xs⟩ := by
  rw [makeClass,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,t,first,rest⟩
    obtain ⟨⟨⟩,u,second,tail⟩ := AsyncMachine.bind.mp rest
    have done := Flow.Runs.read_iff.mp (Flow.VM.execution_iff.mp tail)
    obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp done
    exact ⟨_,modify_iff.mp first,modify_iff.mp second,rfl⟩
  · rintro ⟨t,first,second,rfl⟩
    exact ⟨(),t,modify_iff.mpr first,AsyncMachine.bind.mpr
      ⟨(),_,modify_iff.mpr second,Flow.VM.execution_iff.mpr (.read .done)⟩⟩

theorem class_iff {d : Definition} :
    Ends (makeClass strict ctor xs) h d d.env ↔ defineClass strict ctor h xs = some d := by
  rw [class_steps,defineClass]
  constructor
  · rintro ⟨t,first,second,same⟩
    rw [first]
    change (t.initialize classKey (.object ctor) >>= _) = _
    rw [second]
    exact congrArg some same.symm
  · intro ok
    cases first : h.declare (.script strict) classKey .mutable with
    | none => rw [first] at ok; cases ok
    | some t =>
      rw [first] at ok
      change (t.initialize classKey (.object ctor) >>= _) = _ at ok
      cases second : t.initialize classKey (.object ctor) with
      | none => rw [second] at ok; cases ok
      | some u =>
        rw [second] at ok
        cases ok
        exact ⟨t,rfl,second,rfl⟩

end JsProof.JSCert.Registered.UnicodeEnv
