import Test262ProxyPrototypeSurface

/-!
Only observed exceptions satisfy assert.throws. The callback trace and
postexception store are preserved. Assertion operands are evaluated
before comparison and all subsequent statements see the changed store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Trace := List Event × World

def normal (s : World) (e : Expr) : Option (V × List Event × World) :=
  match evaluate s e with
  | some (.normal v,es,t) => some (v,es,t)
  | _ => none

def raised (s : World) (e : Expr) : Option (Error × List Event × World) :=
  match evaluate s e with
  | some (.abrupt reason,es,t) => some (reason,es,t)
  | _ => none

theorem normal_iff {s e v es t} :
    normal s e = some (v,es,t) ↔ Evaluated s e (.normal v,es,t) := by
  rw [← evaluate_iff,normal]
  cases evaluate s e with
  | none => constructor <;> intro bad' <;> cases bad'
  | some out =>
    obtain ⟨r,_,_⟩ := out
    cases r <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem raised_iff {s e err es t} :
    raised s e = some (err,es,t) ↔ Evaluated s e (.abrupt err,es,t) := by
  rw [← evaluate_iff,raised]
  cases evaluate s e with
  | none => constructor <;> intro bad' <;> cases bad'
  | some out =>
    obtain ⟨r,_,_⟩ := out
    cases r <;> constructor <;> intro eq <;> cases eq <;> rfl

def passes (neg : Bool) (v : V) : Bool :=
  if neg then !Properties.truthy v else decide (v = flag true)

def put (s : World) (decl : Bool) (x : String) (v : V) : Option World :=
  if decl then s.declare x v else s.assign x v

def step (s : World) : Command → Option Trace
  | .reserve names => do return ([],← s.reserve names)
  | .function x => do return ([],← s.defineFunction x)
  | .save decl x e => do
    let (v,es,u) ← normal s e
    return (es,← put u decl x v)
  | .run e => do
    let (_,es,u) ← normal s e
    return (es,u)
  | .same e rhs => do
    let (v,es,u) ← normal s e
    let (w,t) ← u.term [] rhs
    guard (decide (v = w))
    return (es ++ [.same v],t)
  | .truth neg e => do
    let (v,es,u) ← normal s e
    guard (passes neg v)
    return (es ++ [.truth neg],u)
  | .raises expected e => do
    let (reason,es,u) ← raised s e
    guard (decide (reason.kind = expected))
    return (es ++ [.caught reason],u)

inductive Step (s : World) : Command → Trace → Prop where
  | reserve : s.reserve xs = some t → Step s (.reserve xs) ([],t)
  | function : s.defineFunction x = some t → Step s (.function x) ([],t)
  | save : Evaluated s e (.normal v,es,u) → put u decl x v = some t →
    Step s (.save decl x e) (es,t)
  | run : Evaluated s e (.normal v,es,u) → Step s (.run e) (es,u)
  | same : Evaluated s e (.normal v,es,u) → u.term [] rhs = some (v,t) →
    Step s (.same e rhs) (es ++ [.same v],t)
  | truth : Evaluated s e (.normal v,es,u) → passes neg v = true →
    Step s (.truth neg e) (es ++ [.truth neg],u)
  | raises : Evaluated s e (.abrupt reason,es,u) →
    Step s (.raises reason.kind e) (es ++ [.caught reason],u)

theorem step_iff {s c out} : step s c = some out ↔ Step s c out := by
  constructor
  · intro done
    cases c with
    | reserve =>
      rw [step] at done
      obtain ⟨_,hit,done⟩ := unpack done
      cases done; exact .reserve hit
    | function =>
      rw [step] at done
      obtain ⟨_,hit,done⟩ := unpack done
      cases done; exact .function hit
    | save =>
      rw [step] at done
      obtain ⟨⟨_,_,_⟩,hit,done⟩ := unpack done
      obtain ⟨_,bound,done⟩ := unpack done
      cases done; exact .save (normal_iff.mp hit) bound
    | run =>
      rw [step] at done
      obtain ⟨⟨_,_,_⟩,hit,done⟩ := unpack done
      cases done; exact .run (normal_iff.mp hit)
    | same =>
      rw [step] at done
      obtain ⟨⟨v,_,_⟩,hit,done⟩ := unpack done
      obtain ⟨⟨w,_⟩,expected,done⟩ := unpack done
      obtain ⟨_,checked,done⟩ := unpack done
      have eq : v = w := of_decide_eq_true (guarded checked)
      cases done; subst w; exact .same (normal_iff.mp hit) expected
    | truth =>
      rw [step] at done
      obtain ⟨⟨_,_,_⟩,hit,done⟩ := unpack done
      obtain ⟨_,checked,done⟩ := unpack done
      cases done; exact .truth (normal_iff.mp hit) (guarded checked)
    | raises kind e =>
      rw [step] at done
      obtain ⟨⟨reason,_,_⟩,hit,done⟩ := unpack done
      obtain ⟨_,checked,done⟩ := unpack done
      have eq : reason.kind = kind := of_decide_eq_true (guarded checked)
      cases done; subst kind; exact .raises (raised_iff.mp hit)
  · intro ok'
    cases ok' with
    | reserve hit | function hit => rw [step]; exact repack hit rfl
    | save hit bound =>
      rw [step]; refine repack (normal_iff.mpr hit) ?_; exact repack bound rfl
    | run hit => rw [step]; exact repack (normal_iff.mpr hit) rfl
    | same hit expected =>
      rw [step]; refine repack (normal_iff.mpr hit) ?_; refine repack expected ?_
      dsimp only; rw [decide_eq_true rfl]; rfl
    | truth hit checked =>
      rw [step]; refine repack (normal_iff.mpr hit) ?_; dsimp only; rw [checked]; rfl
    | raises hit =>
      rw [step]; refine repack (raised_iff.mpr hit) ?_; dsimp only; rw [decide_eq_true rfl]; rfl

def execute : World → List Command → Option Trace
  | s,[] => some ([],s)
  | s,c :: rest => do
    let (es,t) ← step s c
    let (tail,out) ← execute t rest
    return (es ++ tail,out)

inductive Ran : World → List Command → Trace → Prop where
  | done : Ran s [] ([],s)
  | more : Step s c (es,t) → Ran t cs (tail,out) → Ran s (c :: cs) (es ++ tail,out)

theorem execute_iff {s cs out} : execute s cs = some out ↔ Ran s cs out := by
  constructor
  · intro ok
    induction cs generalizing s out with
    | nil => cases ok; exact .done
    | cons c rest ih =>
      rw [execute] at ok
      obtain ⟨⟨es,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨⟨tail,r⟩,done,ok⟩ := unpack ok
      cases ok
      exact .more (step_iff.mp ran) (ih done)
  · intro ran
    induction ran with
    | done => rfl
    | more step' _ ih =>
      rw [execute]
      refine repack (step_iff.mpr step') ?_
      exact repack ih rfl

theorem Ran.unique {s cs a b} (left : Ran s cs a) (right : Ran s cs b) :
    a = b := Option.some.inj ((execute_iff.mpr left).symm.trans (execute_iff.mpr right))
end JsProof.Test262.ProxyPrototype
