import ObjectGlobalBindingRules

/-!
Top-level declaration instantiation for lists of distinct uninitialized
variables and a class declaration with only uninitialized private fields.
The observable state includes the global environment and the class's
pending instance fields. No expression creates an instance of the class.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode
open Values Objects Objects.TopLevel

def fresh (env : Env) (name : Text) :=
  TopLevel.find (.string name) env.locals = none ∧ env.target.own (.string name) = none

def variables (strict : Bool) (env : Env) : List Text → Option Env
  | [] => some env
  | name :: rest => do
    let next ← env.declare (.script strict) (.string name) .variable
    variables strict next rest

structure Installed (strict : Bool) (env : Env) (xs : List Text) (after : Env) : Prop where
  evaluated : variables strict env xs = some after
  locals : after.locals = env.locals
  parent : after.target.prototype = env.target.prototype
  created : ∀ name ∈ xs, after.target.own (.string name) = some (varProperty .undef) ∧
    after.read (.script strict) (.string name) = some .undef
  untouched : ∀ k, (∀ name ∈ xs, k ≠ .string name) → after.target.own k = env.target.own k

theorem install (strict : Bool) {env : Env} {xs : List Text}
    (openTarget : env.target.extensible = true) (unique : xs.Nodup)
    (absent : ∀ n ∈ xs, fresh env n) : ∃ after, Installed strict env xs after := by
  induction xs generalizing env with
  | nil => exact ⟨env,rfl,rfl,rfl,(fun _ impossible => nomatch impossible),fun _ _ => rfl⟩
  | cons x tail ih =>
    have hx := absent x (.head _)
    have step := declare_script hx.1 hx.2 openTarget strict
    have distinct := List.nodup_cons.mp unique
    let next := globalWrite env (.string x) .undef
    have away : ∀ y ∈ tail, Key.string y ≠ Key.string x := by
      intro y hit eq
      exact distinct.1 (Key.string.inj eq ▸ hit)
    have more : ∀ y ∈ tail, fresh next y := by
      intro y hit
      have old := absent y (.tail _ hit)
      exact ⟨old.1,(Object.own_put_other _ (away y hit) _).trans old.2⟩
    obtain ⟨last,done⟩ := ih (env := next) openTarget distinct.2 more
    refine ⟨last,?_,done.locals,done.parent,?_,?_⟩
    · rw [variables,step]
      exact done.evaluated
    · intro n mem
      cases mem with
      | tail _ hit => exact done.created _ hit
      | head =>
        have same := done.untouched (.string x) (fun y hit => Ne.symm (away y hit))
        have desc := same.trans (Object.own_put ..)
        refine ⟨desc,?_⟩
        simp only [Env.read,done.locals,next,globalWrite,hx.1,desc,varProperty]
    · intro k other
      exact (done.untouched k (fun y hit => other y (.tail _ hit))).trans
        (Object.own_put_other _ (other x (.head _)) _)

def classKey : Key := .string [95]

/-- A Private Name is local to the newly allocated class. No initializer
    runs until construction. The constructor identity is supplied fresh. -/
structure PrivateName where
  owner : ObjectId
  spelling : Text

structure Definition where
  env : Env
  constructorId : ObjectId
  pending : List PrivateName

def fields (ctor : ObjectId) (xs : List Text) := xs.map (PrivateName.mk ctor)

def defineClass (strict : Bool) (ctor : ObjectId) (env : Env) (xs : List Text) :
    Option Definition := do
  let lexical ← env.declare (.script strict) classKey .mutable
  let bound ← lexical.initialize classKey (.object ctor)
  return ⟨bound,ctor,fields ctor xs⟩

theorem distinct_fields (ctor : ObjectId) {xs : List Text} (h : xs.Nodup) :
    (fields ctor xs).Nodup := by
  have name_mem : ∀ (xs : List Text) (n : PrivateName),
      n ∈ fields ctor xs → n.spelling ∈ xs := by
    intro names
    induction names with
    | nil => intro n hit; cases hit
    | cons x tail ih =>
      intro n hit
      cases hit with
      | head => exact .head _
      | tail _ mem => exact .tail _ (ih _ mem)
  induction xs with
  | nil => exact .nil
  | cons x tail ih =>
    have pair := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun dup => pair.1 (name_mem tail _ dup), ih pair.2⟩

theorem define (strict : Bool) (ctor : ObjectId) {env : Env} {xs : List Text}
    (absent : fresh env [95]) (unique : xs.Nodup) :
    ∃ d, defineClass strict ctor env xs = some d ∧ d.env.target = env.target ∧
      d.env.read (.script strict) classKey = some (.object ctor) ∧ d.constructorId = ctor ∧
      d.pending = fields ctor xs ∧ d.pending.Nodup := by
  have step : env.declare (.script strict) classKey .mutable =
      some (env.push classKey ⟨none,true⟩) := by
    simp only [Env.declare,classKey,absent.1]
    rfl
  let start := env.push classKey ⟨none,true⟩
  let last := start.push classKey ⟨some (.object ctor),true⟩
  refine ⟨⟨last,ctor,fields ctor xs⟩,?_,rfl,read_head ..,rfl,rfl,distinct_fields ctor unique⟩
  rw [defineClass,step]
  rfl

end JsProof.Test262.Unicode
