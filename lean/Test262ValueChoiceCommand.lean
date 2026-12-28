import Test262ValueChoiceHeap

/-!
Script bindings and sequenced Test262 helper calls. A SameValue assertion is checked on the actual values and the expression throwing a Test262Error must propagate that exact object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ValueChoice
open Values (Tree Logical Output Interpreter)
open GeneratorMeta (V flag)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Objects.Properties (truthy)
open Values (Datum Text Number)
open GeneratorMeta (num ascii key str unpack repack)
open Objects (Object ObjectId Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

inductive Command where
  | assign (e : Formula)
  | same (actual expected : Formula) (msg : Option Text)
  | throws (e : Formula) (msg : Option Text)
  deriving Lean.ToExpr

inductive Probe where
  | same (actual expected : V) (msg : Option Text)
  | thrown (error : V) (msg : Option Text)

structure Program where
  declaredX : Bool
  localVar : Option (String × Atom)
  functions : Functions
  body : List Command
  deriving Lean.ToExpr

def start (p : Program) :=
  if p.declaredX then put (initial p.functions) "x" .undef else initial p.functions

def prepare (p : Program) : Option World := do
  match p.localVar with
  | none => pure (start p)
  | some (name,a) => do
    let (.normal v,t) ← read a (start p) | none
    pure (put t name v)

def Prepared (p : Program) (h : World) :=
  match p.localVar with
  | none => h = start p
  | some (name,a) => ∃ (v : V) (t : World), read a (start p) = some (Objects.Completion.normal v,t) ∧ h = put t name v

theorem prepare_iff {p h} : prepare p = some h ↔ Prepared p h := by
  unfold prepare Prepared
  cases p.localVar with
  | none => exact ⟨fun ok => (Option.some.inj ok).symm,fun ok => congrArg some ok.symm⟩
  | some a =>
    obtain ⟨x,term⟩ := a
    constructor
    · intro ok
      obtain ⟨⟨c,t⟩,found,ok⟩ := unpack ok
      cases c <;> try cases ok; done
      cases ok
      exact ⟨_,t,found,rfl⟩
    · rintro ⟨_,t,got,rfl⟩
      exact repack got rfl

def step (h : World) : Command → Option (World × Option Probe)
  | .assign e => do
    let _ ← get h "x"
    let (.normal v,t) ← eval read e h | none
    pure (put t "x" v,none)
  | .same a b msg => do
    let (.normal v,t) ← eval read a h | none
    let (.normal w,u) ← eval read b t | none
    guard (v = w)
    pure (u,some (.same v w msg))
  | .throws e msg => do
    let (.throwValue v,t) ← eval read e h | none
    guard (hasPrototype t failureProto v)
    pure (t,some (.thrown v msg))

inductive Done (h : World) : Command → World → Option Probe → Prop where
  | assign (present : get h "x" = some old) (rhs : Runs read e h (.normal v,t)) :
      Done h (.assign e) (put t "x" v) none
  | same (left : Runs read a h (.normal v,t)) (right : Runs read b t (.normal v,u)) :
      Done h (.same a b msg) u (some (.same v v msg))
  | throws (body : Runs read e h (.throwValue v,t)) (classOk : hasPrototype t failureProto v = true) :
      Done h (.throws e msg) t (some (.thrown v msg))

theorem step_iff {h c t event} : step h c = some (t,event) ↔ Done h c t event := by
  constructor
  · intro ok
    cases c with
    | assign e =>
      obtain ⟨_,existsX,ok⟩ := unpack ok
      obtain ⟨⟨result,u⟩,rhs,ok⟩ := unpack ok
      cases result <;> try cases ok; done
      cases ok
      exact .assign existsX ((eval_iff ..).mp rhs)
    | same a b msg =>
      obtain ⟨⟨result,u⟩,left,ok⟩ := unpack ok
      cases result <;> try cases ok; done
      obtain ⟨⟨result,w⟩,right,ok⟩ := unpack ok
      cases result <;> try cases ok; done
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases ok
      cases allowed eq
      exact .same ((eval_iff ..).mp left) ((eval_iff ..).mp right)
    | throws e msg =>
      obtain ⟨⟨result,u⟩,body,ok⟩ := unpack ok
      cases result <;> try cases ok; done
      obtain ⟨_,correct,ok⟩ := unpack ok
      cases ok
      exact .throws ((eval_iff ..).mp body) (allowed correct)
  · intro ok
    cases ok with
    | assign found rhs => exact repack found (repack ((eval_iff ..).mpr rhs) rfl)
    | same left next =>
      exact repack ((eval_iff ..).mpr left) (repack ((eval_iff ..).mpr next) (repack (permit rfl) rfl))
    | throws body classOk =>
      exact repack ((eval_iff ..).mpr body) (repack (permit classOk) rfl)

theorem poison_once {h : World} {msg : Text}
    (declared : h.extra.functions.poison = some msg) (rest : Formula) :
    let expr := Tree.bin .coalesce (.leaf (.call false)) rest
    ∃ t, eval read expr h = some (.throwValue (.object h.nodes.length),t) ∧
      t.extra.calls = false :: h.extra.calls ∧
      hasPrototype t failureProto (.object h.nodes.length) = true := by
  let u := called h false
  have first : eval read (.leaf (.call false)) h = some (raise failureProto msg u) := by
    rw [eval,read,declared]
    rfl
  have info := raised failureProto msg u
  refine ⟨(raise failureProto msg u).2,?_,rfl,info.2.1⟩
  exact (interrupted first .coalesce rest rest rest).1

theorem unreachable {h : World} {a rest} {v : V} (stable : eval read a h = some (.normal v,h))
    (present : v ≠ .primitive .null) (defined : v ≠ .undef) :
    eval read (.bin .coalesce a rest) h = some (.normal v,h) :=
  coalesce_keeps stable present defined rest

end JsProof.Test262.ValueChoice
