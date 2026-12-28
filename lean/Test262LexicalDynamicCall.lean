import Test262LexicalDynamicEval

/-!
A one-argument Function constructor has an empty formal parameter list. Its ordinary body executes only on invocation. The retained frame records the final arguments slot as evidence, not as a global property. The metadata projection covers name, length and the internal prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalDynamic
open Objects
open GeneratorMeta (key num str functionProto fn unpack repack)
open TryFlow (Action)

def callable (name : String) := fn functionProto name 0

structure Generated where
  metadata : Object
  body : Body
  deriving Repr, DecidableEq

def construct (caller : Bool) (b : Body) : Except Runtime.Error Generated :=
  if early .constructor caller b then .error .syntaxError
  else .ok ⟨callable "anonymous",b⟩

theorem construct_iff {caller b f} : construct caller b = .ok f ↔
    b.directive = false ∧ f = ⟨callable "anonymous",b⟩ := by
  obtain ⟨d,a⟩ := b
  cases d <;> simp only [construct,early,strictCode,restricted,Bool.and_true]
  · constructor
    · intro h; cases h; exact ⟨True.intro,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  · constructor
    · intro h; cases h
    · rintro ⟨bad,_⟩; cases bad

theorem metadata (caller b f) (ok : construct caller b = .ok f) :
    f.metadata.prototype = some functionProto ∧
    f.metadata.own (key "name") = some (.data (str "anonymous") false false true) ∧
    f.metadata.own (key "length") = some (.data (num 0) false false true) := by
  rw [(construct_iff.mp ok).2]
  exact ⟨rfl,rfl,rfl⟩

def dynamicBody (a : Statement) : Action Frame Objects.Value := fun s => do
  let (slot,t) ← step false a s
  pure (.normal slot,t)

def invoke (a : Statement) (g : Object) :=
  ReturnFlow.invoke .undef (dynamicBody a) ⟨g,some mapped⟩

theorem invoke_iff {a g v t} : invoke a g = some (v,t) ↔
    ∃ slot, Step false ⟨g,some mapped⟩ a slot t ∧ v = .ok .undef := by
  constructor
  · intro h
    obtain ⟨r,h,discharged⟩ := ReturnFlow.invoke_iff.mp h
    obtain ⟨⟨slot,u⟩,ran,h⟩ := unpack h
    cases h
    cases discharged
    exact ⟨_,step_iff.mp ran,rfl⟩
  · rintro ⟨slot,h,rfl⟩
    exact ReturnFlow.invoke_iff.mpr ⟨.normal slot,repack (step_iff.mpr h) rfl,.fallbackValue⟩

theorem call_arguments (g : Object) (n) :
    invoke (.assign .arguments n) g = some (.ok .undef,⟨g,some (num n)⟩) :=
  invoke_iff.mpr ⟨_,.write (local_write ..),rfl⟩

theorem call_eval {g : Object} {v e c} (had : g.own (key "eval") = some (.data v true e c))
    (n) : ∃ t, invoke (.assign .evaluator n) g = some (.ok .undef,t) ∧
      t.global.own (key "eval") = some (.data (num n) true e c) ∧ t.arguments = some mapped := by
  obtain ⟨t,h,a,b⟩ := global_eval (s := ⟨g,some mapped⟩) had (num n)
  exact ⟨t,invoke_iff.mpr ⟨_,.write h,rfl⟩,a,b⟩

def directBody (caller : Bool) (b : Body) : Action Frame Objects.Value := fun s => do
  let (v,t) ← perform true caller b s
  match v with
  | .syntaxError => pure (.thrown (.object 13),t)
  | .normal x => pure (.normal (some x),t)

theorem direct_normal (g : Object) (a) :
    ReturnFlow.invoke .undef (directBody false ⟨false,.bare .arguments⟩) ⟨g,some a⟩ =
      some (.ok .undef,⟨g,some a⟩) := rfl

theorem direct_abrupt (s : Frame) (b : Body) :
    ReturnFlow.invoke .undef (directBody true b) s = some (.error (.object 13),s) := by
  have err := rejected true true b s (.inr ⟨rfl,rfl⟩)
  exact ReturnFlow.invoke_iff.mpr ⟨.thrown (.object 13),repack err rfl,.thrown⟩

end JsProof.Test262.LexicalDynamic
