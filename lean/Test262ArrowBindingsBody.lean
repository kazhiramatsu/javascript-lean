import Test262ArrowBindingsParameters
import NumberArithmetic

/-!
ECMA-262 (2025) §§13.2, 13.7–8, 14.5, 14.10, 15.3. Returning
an expression and falling off the end of a block differ only in the returned
value. Restrict arithmetic to Number operands, without implicit coercions.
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

inductive Atom where
  | natural (n : Nat)
  | name (x : String)
  | length (x : String)
  deriving Repr, Lean.ToExpr

inductive Term where
  | atom (a : Atom)
  | binary (mul : Bool) (a b : Atom)
  | pair (a b : Atom)
  | object (a : Atom)
  deriving Repr, Lean.ToExpr

inductive Body where
  | concise (e : Term)
  | give (e : Term)
  | discard (e : Term)
  | empty
  deriving Repr, Lean.ToExpr

def Atom.eval (scope : Scope) (h : Store) : Atom → Option V
  | .natural n => some (num n)
  | .name x => scope.lookup x
  | .length x => do
    let v ← scope.lookup x
    property h v (key "length")

def arithmetic (mul : Bool) (a b : V) : Option V := do
  let .primitive (.number x) := a | none
  let .primitive (.number y) := b | none
  let z ← if mul then Compound.BinaryArithmetic.product x y else Compound.BinaryArithmetic.sum x y
  pure (.primitive (.number z))

def Term.eval (s : Scope) (h : Store) : Term → Option (V × Store)
  | .atom a => do pure (← a.eval s h,h)
  | .binary mul a b => do
    let left ← a.eval s h
    let right ← b.eval s h
    let v ← arithmetic mul left right
    pure (v,h)
  | .pair a b => do
    let left ← a.eval s h
    let right ← b.eval s h
    let (oid,u) ← array h [left,right]
    pure (.object oid,u)
  | .object a => do
    let v ← a.eval s h
    let (oid,u) := record h [(key "key",v)]
    pure (.object oid,u)

inductive Evaluates (s : Scope) (h : Store) : Term → V → Store → Prop where
  | atom : a.eval s h = some v → Evaluates s h (.atom a) v h
  | binary : a.eval s h = some x → b.eval s h = some y → arithmetic mul x y = some v →
      Evaluates s h (.binary mul a b) v h
  | pair : a.eval s h = some x → b.eval s h = some y → ArrayResult h [x,y] oid u →
      Evaluates s h (.pair a b) (.object oid) u
  | object : a.eval s h = some v → record h [(key "key",v)] = (oid,u) →
      Evaluates s h (.object a) (.object oid) u

theorem eval_iff {e : Term} {s h v u} :
    e.eval s h = some (v,u) ↔ Evaluates s h e v u := by
  constructor
  · intro ok
    cases e with
    | atom a =>
      obtain ⟨_,read,out⟩ := unpack ok
      cases Option.some.inj out
      exact .atom read
    | binary op a b =>
      obtain ⟨_,left,rest⟩ := unpack ok
      obtain ⟨_,right,run⟩ := unpack rest
      obtain ⟨_,value,out⟩ := unpack run
      cases Option.some.inj out
      exact .binary left right value
    | pair a b =>
      obtain ⟨_,left,rest⟩ := unpack ok
      obtain ⟨_,right,run⟩ := unpack rest
      obtain ⟨⟨i,t⟩,created,out⟩ := unpack run
      cases Option.some.inj out
      exact .pair left right (array_iff.mp created)
    | object a =>
      obtain ⟨x,read,out⟩ := unpack ok
      cases r : record h [(key "key",x)] with
      | mk i t =>
        change (let (i,t) := record h [(key "key",x)]; some (Objects.Value.object i,t)) = _ at out
        rw [r] at out
        cases Option.some.inj out
        exact .object read r
  · intro step
    cases step with
    | atom read => exact repack read rfl
    | binary left right value => exact repack left (repack right (repack value rfl))
    | pair left right created => exact repack left (repack right (repack (array_iff.mpr created) rfl))
    | object read create =>
      refine repack read ?_
      exact congrArg (fun p => some (Objects.Value.object p.1,p.2)) create

def Body.run (scope : Scope) (h : Store) : Body → Option (V × Store)
  | .concise e | .give e => e.eval scope h
  | .empty => some (.undef,h)
  | .discard e => do
    let (_,u) ← e.eval scope h
    pure (.undef,u)

theorem concise_return (e scope h) :
    (Body.concise e).run scope h = (Body.give e).run scope h := rfl

theorem discard_iff {e s h v u} :
    (Body.discard e).run s h = some (v,u) ↔
      v = .undef ∧ ∃ x, Evaluates s h e x u := by
  constructor
  · intro ok
    obtain ⟨⟨x,t⟩,ev,out⟩ := unpack ok
    cases Option.some.inj out
    exact ⟨rfl,x,eval_iff.mp ev⟩
  · rintro ⟨rfl,x,ev⟩
    exact repack (eval_iff.mpr ev) rfl

theorem discard_effects {e s h v u} (ok : (Body.concise e).run s h = some (v,u)) :
    (Body.discard e).run s h = some (.undef,u) := discard_iff.mpr ⟨rfl,v,eval_iff.mp ok⟩

end JsProof.Test262.ArrowBindings
