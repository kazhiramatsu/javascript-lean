import Test262BranchValueBox

/-!
Global var bindings are present before the first test, even if initialized later. Each successful if statement evaluates the selected value, checks strict equality, and leaves the heap unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchValue
open Values (Tree Datum Text Number)
open GeneratorMeta (V num ascii flag key str unpack repack)
open Objects (Heap Outcome Object ObjectId)
open Objects.Properties (truthy)
open ObjectBox (World State put realm)
open CompoundEnv (initial referenceError ctor)
open CompoundMissing (thrown unbound unbound_exact)
open ValueChoice (eval Runs eval_iff test)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

inductive Command where
  | declare (name : String) (arg : Init)
  | compare (b : Branch) (expected : Atom) (message : Text)
  deriving Lean.ToExpr

inductive Program where
  | suite (commands : List Command)
  | caught (b : Branch) (unreached : Branch) (first second : Text)
  deriving Lean.ToExpr

def seed : List Command → World
  | [] => initial
  | .declare x _ :: cs => put (seed cs) x .undef
  | .compare .. :: cs => seed cs

def declared (name : String) : List Command → Bool
  | [] => false
  | .declare x _ :: cs => if x = name then true else declared name cs
  | .compare .. :: cs => declared name cs

theorem hoisted (name : String) (cs : List Command) :
    get (seed cs) name = if declared name cs then some .undef else none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | compare _ _ _ => exact ih
    | declare x _ =>
      rw [seed,declared]
      by_cases same : x = name
      · subst x; rw [sameName,ite_eq_left rfl]; rfl
      · rw [otherName _ _ _ _ same,ite_eq_right same]; exact ih

def step (h : World) : Command → Option World
  | .declare x arg => do
    let (v,t) ← build h arg
    pure (put t x v)
  | .compare b expected _ => do
    let actual ← selected h b
    let v ← value h expected
    guard (ObjectBox.strict actual v)
    pure h

inductive Done (strict : Bool) (h : World) : Command → World → Prop where
  | declared (create : Made h arg v t) :
      Done strict h (.declare x arg) (put t x v)
  | checked (left : Runs (read strict) b.tree h (.normal v,h))
      (right : read strict expected h = some (.normal w,h))
      (same : ObjectBox.strict v w = true) :
      Done strict h (.compare b expected message) h

theorem literal_iff (strict : Bool) (h : World) (a : Atom) (v : V) :
    read strict a h = some (.normal v,h) ↔ value h a = some v := by
  rw [read_result]
  cases value h a <;> constructor <;> intro ok <;> cases ok <;> rfl

theorem step_iff (strict : Bool) {h c t} : step h c = some t ↔ Done strict h c t := by
  constructor
  · intro ok
    cases c with
    | declare x arg =>
      obtain ⟨⟨_,_⟩,built,ok⟩ := unpack ok
      cases ok
      exact .declared (build_iff.mp built)
    | compare b expected msg =>
      obtain ⟨_,left,ok⟩ := unpack ok
      obtain ⟨_,right,ok⟩ := unpack ok
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases ok
      exact .checked ((selected_iff ..).mpr left) ((literal_iff ..).mpr right) (allowed eq)
  · intro ok
    cases ok with
    | declared made => exact repack (build_iff.mpr made) rfl
    | checked left right eq =>
      exact repack ((selected_iff ..).mp left)
        (repack ((literal_iff ..).mp right) (repack (permit eq) rfl))

def run (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do run (← step h c) cs

inductive Series (strict : Bool) : World → List Command → World → Prop where
  | nil : Series strict h [] h
  | cons (first : Done strict h c t) (tail : Series strict t cs u) :
      Series strict h (c::cs) u

theorem run_iff (strict : Bool) {h cs t} : run h cs = some t ↔ Series strict h cs t := by
  induction cs generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok; exact .nil
    · intro ok;cases ok; rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨u,head,tail⟩ := unpack ok
      exact .cons ((step_iff strict).mp head) (ih.mp tail)
    · intro ok
      cases ok with
      | cons one rest => exact repack ((step_iff strict).mpr one) (ih.mpr rest)

def observes : List Command → Bool
  | [] => false
  | .compare .. :: _ => true
  | _ :: cs => observes cs

/-- A successful if with a false condition produces undefined. A
following var declaration is empty and keeps that value. -/
def result (v : Completions.Scalar) : List Command → Completions.Scalar
  | [] => v
  | .declare .. :: cs => result v cs
  | .compare .. :: cs => result .undef cs

theorem finish (v : Completions.Scalar) (cs : List Command) :
    result v cs = if observes cs then .undef else v := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | declare _ _ => exact ih _
    | compare _ _ _ =>
      rw [result,ih,observes]
      cases observes cs <;> rfl

end JsProof.Test262.BranchValue
