import Test262TemplateCacheLex

/-!
Select GetTemplateObject before evaluating arguments. Values are passed
unchanged to the tag. Creating an ordinary closure allocates a new function
and prototype while preserving every existing cache entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCache
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)

namespace Invoke

inductive Arg where
  | value (v : V)
  | name (x : String)
  deriving Repr, Lean.ToExpr

abbrev Code := Literal Arg
abbrev Env := String → Option V

def lookup (env : Env) : Arg → Option V
  | .name x => env x
  | .value v => some v

def values (env : Env) : List (Arg × Segment) → Option (List V)
  | [] => some []
  | (x,_)::rest => do
    let v ← lookup env x
    pure (v::(← values env rest))

def Read (env : Env) : TemplateExpressions.Flow.Rules Arg Unit :=
  fun x h out => ∃ v, lookup env x = some v ∧ out = (.normal v,h)

/-- This expression fragment consists of literals and known data
bindings. Reference resolution never invokes an accessor. -/
theorem evaluated (env : Env) (h : Store) :
    values env xs = some vs ↔ TemplateSteps.Collected (Read env) xs h vs h := by
  constructor
  · intro ok
    induction xs generalizing vs with
    | nil => cases ok; exact .nil
    | cons hd xs ih =>
      obtain ⟨_,_⟩ := hd
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨_,rest,ok⟩ := unpack ok
      cases ok
      exact .cons ⟨_,read,rfl⟩ (ih rest)
  · intro ok
    suffices ∀ t, TemplateSteps.Collected (Read env) xs h vs t → values env xs = some vs from
      this _ ok
    clear ok
    intro t got
    induction got with
    | nil => rfl
    | cons first _ ih =>
      obtain ⟨_,read,eq⟩ := first
      cases eq
      exact repack read (repack ih rfl)

structure Result where
  pointer : ObjectId
  args : List V
  world : State

def Result.actual (r : Result) := Objects.Value.object r.pointer :: r.args

def invoke (w : State) (k : Site) (p : ObjectId) (l : Code) (env : Env) : Option Result := do
  let (i,u) ← request w k p l.parts
  let vs ← values env l.rest
  pure ⟨i,vs,u⟩

structure Called (w : State) (k : Site) (p : ObjectId) (l : Code) (env : Env) (r : Result) : Prop where
  issued : Request w k p l.parts r.pointer r.world
  substitutions : TemplateSteps.Collected (Read env) l.rest r.world.heap r.args r.world.heap

theorem invoke_iff (v : Coherent w) :
    invoke w k p l env = some r ↔ Called w k p l env r := by
  constructor
  · intro ok
    obtain ⟨⟨i,u⟩,get,ok⟩ := unpack ok
    obtain ⟨xs,args,ok⟩ := unpack ok
    cases ok
    exact ⟨(request_iff v.valid).mp get,(evaluated ..).mp args⟩
  · intro ok
    exact repack ((request_iff v.valid).mpr ok.issued)
      (repack ((evaluated ..).mpr ok.substitutions) rfl)

theorem Called.parameters (ok : Called w k p l env r) (v : Coherent w) :
    Live r.world.heap p r.pointer l.parts ∧ r.actual.length = l.parts.length ∧
    Advance w r.world := by
  refine ⟨ok.issued.live v.valid,?_,advance ok.issued⟩
  rw [Result.actual,List.length_cons,ok.substitutions.size,Literal.size,
    Literal.arguments,List.length_map]

def closure (w : State) (name : String) (arity : Nat) : ObjectId × State :=
  let (id,h) := FunctionNew.ordinary w.heap name arity
  (id,⟨h,w.cache⟩)

theorem allocated (w : State) (name arity) :
    Advance w (closure w name arity).2 ∧
    w.heap.node (closure w name arity).1 = none ∧
    (closure w name arity).2.heap.node (closure w name arity).1 =
      some (FunctionNew.ordinaryFunction name arity w.heap.nodes.length) := by
  obtain ⟨_,_,fresh,_,present,old,_⟩ := FunctionNew.pair w.heap name arity
  exact ⟨grows old,fresh,present⟩

end Invoke

end JsProof.Test262.TemplateCache
