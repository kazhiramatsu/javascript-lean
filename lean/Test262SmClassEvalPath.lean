import Test262SmClassEvalThis

/-!
The source evaluator threads the activation through each arrow and each admitted direct eval. Parsing to a single action is a verified optimization, valid for arbitrary nesting depth and any initial receiver or exception state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


inductive Path : Nat → Expr → Leaf → Prop
  | term : Path (n+1) (.term l) l
  | arrow : Path n e l → Path (n+1) (.arrow e) l
  | direct : Parsed source e → Path n e l → Path (n+1) (.direct source) l

def focus : Nat → Expr → Option Leaf
  | 0,_ => none
  | _+1,.term l => some l
  | n+1,.arrow e => focus n e
  | n+1,.direct s => do focus n (← decode s)

theorem focus_iff {n e l} : focus n e = some l ↔ Path n e l := by
  induction n generalizing e with
  | zero => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | succ n ih =>
    cases e with
    | term =>
      exact ⟨fun h => by cases h;exact .term,fun h => by cases h;rfl⟩
    | arrow =>
      exact ⟨fun h => .arrow (ih.mp h),fun h => by cases h with | arrow sub => exact ih.mpr sub⟩
    | direct =>
      constructor
      · intro hit
        obtain ⟨e,read,done⟩ := unpack hit
        exact .direct (decode_iff.mp read) (ih.mp done)
      · intro h
        cases h with
        | direct body tail => exact repack (decode_iff.mpr body) (ih.mpr tail)

-- Arrow functions have lexical this. Eval code contributes a declarative
-- record, which likewise lacks its own this binding. Both reach the
-- same active derived constructor, even for a nested SuperCall.
inductive Layer where | arrow | eval | constructor (id : Nat)

def thisEnvironment : List Layer → Option Nat
  | [] => none
  | .constructor i::_ => some i
  | _::outer => thisEnvironment outer

inductive Route : Expr → Leaf → List Layer → List Layer → Prop
  | term : Route (.term l) l chain chain
  | arrow : Route e l (.arrow::chain) final → Route (.arrow e) l chain final
  | direct : Parsed code e → Route e l (.eval::chain) final →
      Route (.direct code) l chain final

theorem Path.route {n e l} (path : Path n e l) (outer : List Layer) :
    ∃ inner, Route e l outer inner ∧ thisEnvironment inner = thisEnvironment outer := by
  induction path generalizing outer with
  | term => exact ⟨_,.term,rfl⟩
  | arrow _ ih =>
    obtain ⟨_,inside,same⟩ := ih (.arrow::outer)
    exact ⟨_,.arrow inside,same⟩
  | direct read _ ih =>
    obtain ⟨_,inside,same⟩ := ih (.eval::outer)
    exact ⟨_,.direct read inside,same⟩

abbrev Evaluate := Expr → Activation → Option ResultOf

def engine (run : Evaluate) : EvalResult.Engine Expr Activation where
  parse input := (decode input).map fun e => .body false e
  eval direct strict e s := do
    guard (direct && strict)
    run e s

def evaluate : Nat → Evaluate
  | 0 => fun _ _ => none
  | n+1 => fun e s =>
    match e with
    | .term l => some (execute l s)
    | .arrow a => evaluate n a s
    | .direct body => EvalResult.perform (engine (evaluate n)) true ⟨true,true⟩
        (.primitive (.text body)) s

def Direct (n : Nat) (source : Text) (l : Leaf) (s : Activation) :=
  EvalResult.Performs (engine (evaluate n)) true ⟨true,true⟩
    (.primitive (.text source)) s (execute l s).1 (execute l s).2

theorem performs {n source e l s} (read : Parsed source e)
    (ran : evaluate n e s = some (execute l s)) : Direct n source l s := by
  have parsed : (engine (evaluate n)).parse source = some (.body false e) := by
    change (decode source).map _ = _
    rw [decode_iff.mpr read];rfl
  unfold Direct
  rw [← transfer l s]
  exact .complete (text:=source) rfl rfl parsed ran

theorem Path.equivalent {n e l} (path : Path n e l) (s : Activation) :
    evaluate n e s = some (execute l s) := by
  induction path with
  | term => rfl
  | arrow _ ih => exact ih
  | direct read _ ih => exact EvalResult.perform_iff.mpr (performs read ih)

theorem Path.direct_call {n source l} (path : Path (n+1) (.direct source) l) (s : Activation) :
    Direct n source l s := by
  cases path with
  | direct read tail => exact performs read (tail.equivalent s)

theorem disallowed (n : Nat) (s : Activation) (code : Text) :
    EvalResult.perform (engine (evaluate n)) false ⟨true,true⟩
      (.primitive (.text code)) s = none := rfl

end JsProof.Test262.SmClassEval
