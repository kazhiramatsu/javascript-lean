import Test262GeneratorMetaRealm
import Test262RuntimeDynamic
import Test262ScopeEvalInstantiation
import Test262ReturnFlowCall

/-!
Projected ordinary global object and the one mutable local binding in zero-argument calls. The intrinsic eval starts as an existing non-enumerable writable property. These operations fail closed on unsupported own descriptors. The modeled keys have no inherited setter or global lexical binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalDynamic
open Objects
open GeneratorMeta (key num str fn functionProto)

inductive Restricted where
  | evaluator | arguments
  deriving Repr, DecidableEq, Lean.ToExpr

def Restricted.name : Restricted → String
  | .evaluator => "eval"
  | .arguments => "arguments"

def Restricted.read : String → Option Restricted
  | "eval" => some .evaluator
  | "arguments" => some .arguments
  | _ => none

theorem restricted (x : Restricted) : Runtime.Dynamic.strictReserved x.name = true := by
  cases x <;> rfl

inductive Statement where
  | bare (name : Restricted)
  | assign (name : Restricted) (amount : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Statement.target : Statement → Restricted
  | .bare x | .assign x _ => x

def intrinsic : Objects.Value := .object 10
def created : Objects.Value := .object 11
def mapped : Objects.Value := .object 12

def freshRealm : Object :=
  { properties := [(key "eval",.data intrinsic true false true)] }

def declare (g : Object) (k : Key) (deletable : Bool) : Option Object :=
  match g.own k with
  | some _ => some g
  | none => if g.extensible then some (g.put k (.data .undef true true deletable)) else none

theorem declare_existing {g : Object} {k d} (had : g.own k = some d) (flag) :
    declare g k flag = some g := by
  rw [declare,had]

theorem declare_new {g : Object} {k} (missing : g.own k = none)
    (ext : g.extensible = true) (flag) :
    ∃ t, declare g k flag = some t ∧ t.own k = some (.data .undef true true flag) ∧
      ∀ q, q ≠ k → t.own q = g.own q := by
  rw [declare,missing,ext]
  exact ⟨_,rfl,Object.own_put ..,fun _ ne => Object.own_put_other g ne _⟩

def put (g : Object) (k : Key) (v : Objects.Value) : Option Object :=
  match g.own k with
  | some (.data _ true e c) => some (g.put k (.data v true e c))
  | none => if g.extensible then some (g.put k (.fresh v)) else none
  | _ => none

theorem assign_preserves {g : Object} {k v e c} (had : g.own k = some (.data v true e c))
    (w) : ∃ t, put g k w = some t ∧ t.own k = some (.data w true e c) ∧
      ∀ q, q ≠ k → t.own q = g.own q := by
  rw [put,had]
  exact ⟨_,rfl,Object.own_put ..,fun _ ne => Object.own_put_other g ne _⟩

theorem assign_new {g : Object} {k} (missing : g.own k = none)
    (ext : g.extensible = true) (w) :
    ∃ t, put g k w = some t ∧ t.own k = some (.fresh w) ∧
      ∀ q, q ≠ k → t.own q = g.own q := by
  rw [put,missing,ext]
  exact ⟨_,rfl,Object.own_put ..,fun _ ne => Object.own_put_other g ne _⟩

structure Frame where
  global : Object
  arguments : Option Objects.Value
  deriving Repr, DecidableEq

def localName (x : Restricted) (s : Frame) : Bool :=
  decide (x = .arguments) && s.arguments.isSome

def bindVar (s : Frame) (x : Restricted) (deletable : Bool) : Option Frame := do
  if localName x s then pure s
  else pure {s with global := ← declare s.global (key x.name) deletable}

def setValue (s : Frame) (x : Restricted) (v : Objects.Value) : Option Frame := do
  if localName x s then pure {s with arguments := some v}
  else pure {s with global := ← put s.global (key x.name) v}

theorem local_var (g : Object) (a d) :
    bindVar ⟨g,some a⟩ .arguments d = some ⟨g,some a⟩ := rfl

theorem local_write (g : Object) (a v) :
    setValue ⟨g,some a⟩ .arguments v = some ⟨g,some v⟩ := rfl

theorem global_eval {s : Frame} {v e c} (had : s.global.own (key "eval") = some (.data v true e c))
    (w) : ∃ t, setValue s .evaluator w = some t ∧
      t.global.own (key "eval") = some (.data w true e c) ∧ t.arguments = s.arguments := by
  obtain ⟨t,h,touch,_⟩ := assign_preserves had w
  exact ⟨⟨t,s.arguments⟩,GeneratorMeta.repack h rfl,touch,rfl⟩

end JsProof.Test262.LexicalDynamic
