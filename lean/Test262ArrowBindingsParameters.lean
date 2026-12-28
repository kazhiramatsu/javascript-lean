import Test262ArrowBindingsArray

/-!
ECMA-262 (2025) §§10.2.11, 13.3.8, 15.1 and 15.3. Initialize plain parameters
in the supplied order. Destructuring must read a data property before deciding whether
to use the initializer. Rest creates a new dense array out of the unconsumed suffix.
There is no arguments object or local this binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowBindings
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open Objects.Iteration

inductive Params where
  | empty
  | one (name : String)
  | pair (a b : String)
  | fallback (name : String) (n : Nat)
  | field (name : String) (n : Nat)
  | rest (first : Option String) (name : String)
  deriving Repr, Lean.ToExpr

def Params.arity : Params → Nat
  | .empty | .fallback .. | .rest none _ => 0
  | .one _ | .field .. | .rest (some _) _ => 1
  | .pair .. => 2

theorem arity_default (x n) :
    (Params.fallback x n).arity = 0 ∧ (Params.field x n).arity = 1 := ⟨rfl,rfl⟩

structure Scope where
  bindings : Env
  outer : Env

def Scope.lookup (s : Scope) (x : String) := fetch x s.bindings <|> fetch x s.outer

/-- An arrow has no implicit arguments object, even in sloppy code. -/
theorem arguments_outer {s : Scope} (free : fetch "arguments" s.bindings = none) :
    s.lookup "arguments" = fetch "arguments" s.outer := by
  rw [Scope.lookup,free]; rfl

theorem simple_agrees (strict args outer names x) :
    (Scope.mk (initializeNames names args) outer).lookup x =
      (FunctionReturn.enter strict names args outer).get x := rfl

theorem first_binding (x v env outer) :
    (Scope.mk ((x,v)::env) outer).lookup x = some v := by
  rw [Scope.lookup,fetch,ite_eq_left rfl]; rfl

theorem no_actual (x xs outer) :
    (Scope.mk (initializeNames (x::xs) []) outer).lookup x = some .undef :=
  first_binding x .undef _ _

def initializeDefault (n : Nat) : V → V
  | .primitive .undef => num n
  | v => v

theorem fallback_defined (n) {v : V} (defined : v ≠ .undef) : initializeDefault n v = v := by
  cases v with
  | object _ | symbol _ => rfl
  | primitive d => cases d <;> first | rfl | exact (defined rfl).elim

def leading : List V → V
  | [] => .undef
  | v::_ => v

def suffix (hd : Option String) (args : List V) :=
  if hd.isSome then args.tail else args

def withRest (hd : Option String) (name : String) (args : List V) (id : ObjectId) :=
  (name,Objects.Value.object id) :: initializeNames hd.toList args

def Params.bind (p : Params) (h : Store) (args : List V) : Option (Env × Store) := do
  match p with
  | .empty => pure ([],h)
  | .one x => pure (initializeNames [x] args,h)
  | .pair a b => pure (initializeNames [a,b] args,h)
  | .fallback x n => pure ([(x,initializeDefault n (leading args))],h)
  | .field x n =>
    let v ← property h (leading args) (key x)
    pure ([(x,initializeDefault n v)],h)
  | .rest hd name =>
    let (id,t) ← array h (suffix hd args)
    pure (withRest hd name args id,t)

theorem omitted (x n h) (args : List V) :
    (Params.fallback x n).bind h [] = some ([(x,num n)],h) ∧
    (Params.fallback x n).bind h (.undef::args) = some ([(x,num n)],h) := ⟨rfl,rfl⟩

theorem supplied (x n h) {v : V} (defined : v ≠ .undef) (args) :
    (Params.fallback x n).bind h (v::args) = some ([(x,v)],h) := by
  change some ([(x,initializeDefault n v)],h) = _
  rw [fallback_defined n defined]

theorem field_iff {x n h i args env u} :
    (Params.field x n).bind h (.object i::args) = some (env,u) ↔
      ∃ v, Objects.Get FunctionNew.deny h i (key x) (.object i) h.nodes.length (.normal v,h) ∧
        env = [(x,initializeDefault n v)] ∧ u = h := by
  constructor
  · intro ok
    obtain ⟨v,got,result⟩ := unpack ok
    have read := property_observed got
    cases Option.some.inj result
    exact ⟨v,read,rfl,rfl⟩
  · rintro ⟨v,read,rfl,rfl⟩
    exact repack (property_iff.mpr ⟨_,read⟩) rfl

theorem rest_iff {hd name h args env u} :
    (Params.rest hd name).bind h args = some (env,u) ↔
    ∃ id, ArrayResult h (suffix hd args) id u ∧ env = withRest hd name args id := by
  constructor
  · intro ok
    obtain ⟨⟨i,t⟩,made,result⟩ := unpack ok
    cases Option.some.inj result
    exact ⟨i,array_iff.mp made,rfl⟩
  · rintro ⟨id,ready,rfl⟩
    exact repack (array_iff.mpr ready) rfl

theorem rest_shape {hd name h args env u}
    (ok : (Params.rest hd name).bind h args = some (env,u)) (outer) :
    ∃ id t, (Scope.mk env outer).lookup name = some (.object id) ∧
      h.node id = none ∧ u.node id = some t ∧
      Objects.Arrays.lengthOf t = some ((suffix hd args).length,true) ∧
      ∀ i, i < Objects.Arrays.maxLength →
        t.own (Objects.Assign.indexKey i) =
          (Dense.lookup (suffix hd args) i).map Descriptor.fresh := by
  obtain ⟨id,made,rfl⟩ := rest_iff.mp ok
  obtain ⟨fresh,t,fields⟩ := array_shape (array_iff.mpr made)
  exact ⟨id,t,first_binding _ _ _ _,fresh,fields⟩

end JsProof.Test262.ArrowBindings
