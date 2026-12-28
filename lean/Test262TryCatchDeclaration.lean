import Test262TryCatchLaws

/-!
A catch body contributes var declarations to the surrounding Script. Their initializers run after the catch binding is established. An own foo on the thrown object is a separate property. The declaration is projected to its final binding, property or empty function call as selected by the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCatch
open JsProof.Values (Datum)
open GeneratorMeta (unpack repack)

def accept (body : Action) (handle : Handler) (s : World) : Option World := do
  let (.normal _,t) ← TryFlow.run .undef body (some handle) none s | none
  pure t

def Accepted (body : Action) (handle : Handler) (s t : World) :=
  ∃ slot, TryFlow.Execution .undef body (some handle) none s (.normal slot,t)

theorem accept_iff {body k s t} : accept body k s = some t ↔ Accepted body k s t := by
  constructor
  · intro hit
    obtain ⟨⟨r,w⟩,flow,eq⟩ := unpack hit
    cases r with
    | normal => cases eq;exact ⟨_,TryFlow.run_iff.mp flow⟩
    | _ => cases eq
  · rintro ⟨_,ok⟩
    exact repack (TryFlow.run_iff.mpr ok) rfl

inductive Seed where
  | error | data (v : Datum) | method (v : Datum)
  deriving Lean.ToExpr

inductive Initializer where
  | none | value (v : Datum) | emptyFunction
  deriving Lean.ToExpr

inductive ReadBack where
  | binding | call | member
  deriving Lean.ToExpr

structure Decl where
  payload : Seed
  rhs : Initializer
  test : ReadBack
  expected : Datum
  deriving Lean.ToExpr

def Seed.initial (q : Seed) : World :=
  let globals := [global "foo" .undef]
  match q with
  | .error => realm globals [] {}
  | .data v => realm (global "o" (.object 2)::globals) []
    {prototype := some 0,properties := [field "foo" (.primitive v)]}
  | .method _ => realm (global "o" (.object 2)::globals) []
    {prototype := some 0,properties := [field "foo" (.object 9)]}

def Seed.attempt (strict : Bool) : Seed → Action
  | .error => TryFlow.raise (.object 3)
  | _ => fun s => do
    let o ← fetch strict "o" s
    pure (.thrown o,s)

def declareVar (strict : Bool) : Initializer → Action
  | .none => TryFlow.empty
  | .value v => fun s => do
    let t ← write strict "foo" (.primitive v) s
    pure (.normal none,t)
  | .emptyFunction => fun s => do
    let t ← write strict "foo" (.object 10) s
    pure (.normal none,t)

def seen (strict : Bool) (s : World) : ReadBack → Option V
  | .binding => fetch strict "foo" s
  | .member => do property s (← fetch strict "o" s) "foo"
  | .call => do
    let .object 10 ← fetch strict "foo" s | none
    let .ok answer ← TryFlow.discharge (V := V) .undef (.normal none) | none
    pure answer

def Decl.answer (p : Decl) (strict : Bool) : Option V := do
  let t ← accept (p.payload.attempt strict) (catchAs "e" (declareVar strict p.rhs))
    p.payload.initial
  seen strict t p.test

def Decl.Right (p : Decl) (strict : Bool) : Prop :=
  ∃ t, Accepted (p.payload.attempt strict) (catchAs "e" (declareVar strict p.rhs))
    p.payload.initial t ∧ seen strict t p.test = some (.primitive p.expected)

theorem declaration_iff {p : Decl} {strict} :
    p.answer strict = some (.primitive p.expected) ↔ p.Right strict := by
  constructor
  · intro hit
    obtain ⟨t,flow,ok⟩ := unpack hit
    exact ⟨_,accept_iff.mp flow,ok⟩
  · rintro ⟨_,flow,ok⟩
    exact repack (accept_iff.mpr flow) ok

theorem hoisted (strict : Bool) (p : Seed) :
    fetch strict "foo" p.initial = some .undef := by cases p <;> rfl

theorem non_alias (strict : Bool) (old new : Datum) :
    let initial := Seed.data old
    let p : Decl := ⟨initial,.value new,.member,old⟩
    p.Right strict := by
  dsimp only
  apply declaration_iff.mp
  cases strict <;> rfl

theorem var_escapes (strict : Bool) (seed : Seed) (x : Datum) :
    Decl.Right ⟨seed,.value x,.binding,x⟩ strict := by
  apply declaration_iff.mp
  cases seed <;> cases strict <;> rfl

theorem separate_functions (strict : Bool) (v : Datum) :
    Decl.Right ⟨.method v,.emptyFunction,.call,.undef⟩ strict := by
  apply declaration_iff.mp
  cases strict <;> rfl

end JsProof.Test262.TryCatch
