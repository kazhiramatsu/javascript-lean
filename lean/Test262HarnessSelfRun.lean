import Test262HarnessSelfCatch

/-!
A trace distinguishes an ordinary successful assertion from one whose
throw the test itself expects. The optional immediately invoked function
shadows only TypeError. Its catch clauses restore the captured lexical
chain, then the function returns to the original caller.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack)
open TryCatch (World Action Handler fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Effect where
  | start | reset | bindObj | setObj | capture | bindAsync | realm | custom
  deriving Lean.ToExpr

def Effect.eval (strict : Bool) (s : World) : Effect → Option World
  | .start => declare strict "threw" (flag false) s
  | .reset => write strict "threw" (flag false) s
  | .bindObj => createVar "obj" s
  | .setObj => do
    let _ ← fetch strict "obj" s
    let (id,t) := s.allocate plain
    write strict "obj" (.object id) t
  | .capture => do
    let intrinsic ← fetch strict "TypeError" s
    declare strict "intrinsicTypeError" intrinsic s
  | .bindAsync => do
    let (id,t) := s.allocate {prototype := some 28}
    let obj ← t.node id
    let proto ← obj.prototype
    declare strict "asyncFunProto" (.object proto) t
  | .realm => declare strict "realmGlobal" (.object 29) s
  | .custom => declare strict "MyError" (.object 18) s

inductive Statement where
  | effect (a : Effect)
  | direct (c : Call)
  | protectedCall (checkSign : Bool) (c : Call)
  deriving Lean.ToExpr

def Statement.tests : Statement → Bool
  | .effect _ => false
  | _ => true

def step (strict : Bool) (s : World) : Statement → Option World
  | .effect a => a.eval strict s
  | .direct c => do
    let (.normal _,t) ← c.run strict s | none
    return t
  | .protectedCall sign c => caught strict sign c s

inductive Step (strict : Bool) (s : World) : Statement → World → Prop where
  | effect : a.eval strict s = some t → Step strict s (.effect a) t
  | direct : c.run strict s = some (.normal v,t) → Step strict s (.direct c) t
  | handled : Caught strict sign c s t → Step strict s (.protectedCall sign c) t

theorem step_sound {strict s stmt t} (ok : step strict s stmt = some t) :
    Step strict s stmt t := by
  cases stmt with
  | effect => exact .effect ok
  | protectedCall => exact .handled (caught_sound ok)
  | direct c =>
    rw [step] at ok
    obtain ⟨⟨r,h⟩,run,res⟩ := unpack ok
    cases r <;> try cases res
    exact .direct run

def execute (strict : Bool) : World → List Statement → Option World
  | h,[] => some h
  | h,c::rest => do
    let t ← step strict h c
    execute strict t rest

inductive Trace (strict : Bool) : World → List Statement → World → Prop where
  | done : Trace strict h [] h
  | next : Step strict h stmt s → Trace strict s rest t → Trace strict h (stmt::rest) t

theorem execute_sound {strict s stmts t} (ok : execute strict s stmts = some t) :
    Trace strict s stmts t := by
  induction stmts generalizing s with
  | nil => cases ok; exact .done
  | cons c rest ih =>
    rw [execute] at ok
    obtain ⟨_,first,tail⟩ := unpack ok
    exact .next (step_sound first) (ih tail)

structure Program where
  top : List Statement
  nested : Option (List Statement)
  deriving Lean.ToExpr

def shadowType (h : World) := TryCatch.enter h [("TypeError",.object 20)]

def inside (strict : Bool) (h : World) : Option (List Statement) → Option World
  | none => some h
  | some cs => do
    let t ← execute strict (shadowType h) cs
    return TryCatch.enter t h.extra.inside

def Inside (strict : Bool) (h : World) (t : World) : Option (List Statement) → Prop
  | none => h = t
  | some cs => ∃ u, Trace strict (shadowType h) cs u ∧ TryCatch.enter u h.extra.inside = t

def run (strict : Bool) (p : Program) : Option World := do
  let s ← execute strict initial p.top
  inside strict s p.nested

def Runs (strict : Bool) (p : Program) :=
  ∃ s t, Trace strict initial p.top s ∧ Inside strict s t p.nested

theorem run_sound {strict p} (ok : (run strict p).isSome = true) : Runs strict p := by
  cases h : run strict p with
  | none => rw [h] at ok; cases ok
  | some t =>
    unfold run at h
    obtain ⟨s,top,rest⟩ := unpack h
    refine ⟨s,t,execute_sound top,?_⟩
    cases env : p.nested with
    | none => rw [env] at rest; exact Option.some.inj rest
    | some cs =>
      rw [env,inside] at rest
      obtain ⟨u,body,finish⟩ := unpack rest
      exact ⟨u,execute_sound body,Option.some.inj finish⟩

def approved (p : Program) :=
  (p.top ++ p.nested.getD []).any Statement.tests &&
  (run false p).isSome && (run true p).isSome

theorem sound {p} (ok : approved p = true) (strict : Bool) : Runs strict p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true] at ok
  cases strict
  · exact run_sound ok.1.2
  · exact run_sound ok.2

end JsProof.Test262.HarnessSelf
