import Test262StatementPairRead
import ObjectDefineOwn

/-!
ES2025 §§16.1.7 and 19.2.1.3. Distinguish script-global function declarations from deletable declarations in direct sloppy eval and local declarations in direct strict eval. Lexical declarations start uninitialized in all three cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPair
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)

inductive Place where
  | script (strict : Bool)
  | direct (strict : Bool)

def Place.goal : Place → Objects.TopLevel.Goal
  | .script b | .direct b => .script b

structure Frame where
  heap : Store
  env : Env
  closure : Option Closure := none

def fresh (g : Object) (h : Store) : Frame := ⟨h,⟨g,[]⟩,none⟩

/-- An additional Set follows CreateGlobalFunctionBinding's descriptor write.
No inherited getter or setter can intervene after this own data definition. -/
def publish (g : Object) (deletable : Bool) (v : V) : Option Object := do
  guard (g.own (key "fn") = none)
  let next ← Objects.Properties.define g (key "fn") (.full (.data v true true deletable))
  LexicalDynamic.put next (key "fn") v

theorem published {g b v t} (ok : publish g b v = some t) :
    g.own (key "fn") = none ∧ g.extensible = true ∧
    t.own (key "fn") = some (.data v true true b) ∧
    ∀ k, k ≠ key "fn" → t.own k = g.own k := by
  obtain ⟨_,room,ok⟩ := unpack ok
  have absent := allowed room
  obtain ⟨u,defined,wrote⟩ := unpack ok
  obtain ⟨_,ext,rfl⟩ := (Objects.Properties.create_iff absent).mp defined
  change LexicalDynamic.put (g.put (key "fn") (.data v true true b)) (key "fn") v = _ at wrote
  rw [LexicalDynamic.put,Objects.Object.own_put] at wrote
  cases wrote
  refine ⟨absent,ext,Objects.Object.own_put ..,fun k different => ?_⟩
  rw [Objects.Object.own_put_other _ different,Objects.Object.own_put_other _ different]

def bindFunction (place : Place) (env : Env) (v : V) : Option Env :=
  match place with
  | .direct true => do
    let e ← env.declare place.goal (key "fn") .mutable
    e.initialize (key "fn") v
  | .direct false => do pure {env with target := ← publish env.target true v}
  | .script _ => do pure {env with target := ← publish env.target false v}

theorem local_function {g v e}
    (ok : bindFunction (.direct true) ⟨g,[]⟩ v = some e) :
    e.target = g ∧ e.read (.script true) (key "fn") = some v := by
  change ((Env.mk g []).push (key "fn") ⟨none,true⟩).initialize (key "fn") v = _ at ok
  rw [Objects.TopLevel.initialize_head] at ok
  cases ok
  exact ⟨rfl,Objects.TopLevel.read_head ..⟩

theorem global_function {place env v e}
    (outside : place ≠ Place.direct true)
    (ok : bindFunction place env v = some e) :
    e.locals = env.locals ∧
    e.target.own (key "fn") = some (.data v true true (match place with
      | .direct _ => true | .script _ => false)) := by
  cases place with
  | direct strict =>
    cases strict with
    | true => exact nomatch outside rfl
    | false =>
      obtain ⟨_,made,r⟩ := unpack ok
      cases r
      exact ⟨rfl,(published made).2.2.1⟩
  | script =>
    obtain ⟨_,made,r⟩ := unpack ok
    cases r
    exact ⟨rfl,(published made).2.2.1⟩

def reserveClass (place : Place) (head : Head) (env : Env) : Option Env :=
  match head with
  | .cls => env.declare place.goal (key "C") .mutable
  | _ => some env

def reserveGroup (place : Place) (last : Last) (env : Env) : Option Env :=
  match last with
  | .bindings _ => do
    let e ← env.declare place.goal (key "a") .mutable
    let e ← e.declare place.goal (key "b") .mutable
    e.declare place.goal (key "c") .mutable
  | _ => some env

def prepare (place : Place) (p : Program) (s : Frame) : Option Frame := do
  let env ← reserveGroup place p.last (← reserveClass place p.first s.env)
  match p.first with
  | .fn =>
    let (i,h) := FunctionNew.ordinary s.heap "fn" 0
    pure ⟨h,← bindFunction place env (.object i),none⟩
  | _ => pure ⟨s.heap,env,none⟩

end JsProof.Test262.StatementPair
