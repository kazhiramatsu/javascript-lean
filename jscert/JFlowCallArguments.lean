import JFlowFrames

/-!
An argument list is evaluated in order. A failed argument cannot
trigger later arguments or the callee. The formulas retain the exact
abrupt completion even if the corresponding formal parameter is unused.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.CallArguments
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers
abbrev ArgumentsResult := Except BinaryScript.Fault (List Int)

def project : ArgumentsResult → Flow.Exit (List Val)
  | .ok xs => .ok (xs.map big)
  | .error err => .error (fault err)

def prepend (a : Answer) (b : ArgumentsResult) : ArgumentsResult :=
  match a with
  | .ok x => b.map (x :: ·)
  | .error err => .error err

def useArgs (args : ArgumentsResult) (k : List Int → Answer) : Answer :=
  match args with
  | .ok xs => k xs
  | .error err => .error err

variable {m : Module} {keys : List String} {fn : Flow.Decl} {cs : Contracts}
  {e : Flow.Expr} {es : List Flow.Expr} {name : String} {i : Nat}

structure Vector (m : Module) (keys : List String) (es : List Flow.Expr) where
  values : InputsByName → ArgumentsResult
  pass : InputsByName → (List Int → Answer) → Answer
  forward : ∀ f k, pass f k = useArgs (values f) k
  size : ∀ input xs, values input = .ok xs → xs.length = es.length
  runs : ∀ {cs}, Permitted m cs → ∀ {s input}, Local m s keys input →
    Runs (guarded m cs) (arguments m es) s (project (values input)) s

def empty : Vector m keys [] where
  values _ := .ok []
  pass _ k := k []
  forward := by intro _ _; rfl
  size := by intro _ _ eq; cases eq; rfl
  runs := by intro _ _ _ _ _; rw [arguments]; exact .done

def cons (a : Calculation m keys e) (b : Vector m keys es) : Vector m keys (e::es) where
  values f := prepend (a.compute f) (b.values f)
  pass f k := Integers.step (a.compute f) (fun x => b.pass f (fun xs => k (x :: xs)))
  forward := by
    intro input k
    cases val : a.compute input with
    | error => rfl
    | ok i =>
      change b.pass input (fun xs => k (i :: xs)) = _
      rw [b.forward]
      cases b.values input <;> rfl
  size := by
    intro input xs hit
    cases h : a.compute input with
    | error => rw [h] at hit; cases hit
    | ok x =>
      cases k : b.values input with
      | error => rw [h,k] at hit; cases hit
      | ok ys =>
        rw [h,k] at hit
        cases hit
        exact congrArg Nat.succ (b.size _ _ k)
  runs := by
    intro cs permit s f frame
    have one := a.runs permit frame
    cases h : a.compute f with
    | error err =>
      rw [h] at one
      exact Application.first_error one
    | ok x =>
      rw [h] at one
      have more := b.runs permit frame
      cases k : b.values f with
      | error err =>
        rw [k] at more
        exact Application.later_error one more
      | ok ys =>
        rw [k] at more
        exact Runs.argumentsCons one more

def gather (read : (e : Flow.Expr) → Option (Calculation m keys e)) :
    (es : List Flow.Expr) → Option (Vector m keys es)
  | [] => some empty
  | e::es => do return cons (← read e) (← gather read es)

structure Procedure (m : Module) (fn : Flow.Decl) where
  distinct : fn.params.Nodup
  expr : Flow.Expr
  single : fn.body = [.ret expr]
  code : Calculation m fn.params expr

theorem Procedure.runs (p : Procedure m fn) (permit : Permitted m cs)
    (h : Heap) (r : Val) (input : InputsByName) (extra : List Val) :
    let s := Certificate.entry fn h r (Arguments.pack fn.params input ++ extra)
    Runs (guarded m cs) (body m fn.body) s (Exponent.result (p.code.compute input)) s := by
  rw [p.single]
  exact Application.returned (p.code.runs permit (entered m fn h r input extra))

theorem Procedure.called (p : Procedure m fn) (permit : Permitted m cs)
    (whereAt : Module.functionAt m i = some fn) (s : World) (xs : List Int)
    (size : fn.params.length ≤ xs.length) :
    Runs (guarded m cs) (.send (.invoke i .undef (xs.map big))) s
      (Exponent.result (p.code.compute (assign fn.params xs))) s := by
  let f := assign fn.params xs
  let extra := (xs.drop fn.params.length).map big
  have step := Application.invoke whereAt (permit i fn whereAt s f extra)
    (p.runs permit s.heap .undef f extra)
  rw [← packed p.distinct size]
  exact step

def call (free : name ∉ keys) (found : Module.resolve m name = some i)
    (whereAt : Module.functionAt m i = some fn) (p : Procedure m fn)
    (args : Vector m keys es) (enough : fn.params.length ≤ es.length) :
    Calculation m keys (.call (.ident name) es) where
  compute input := args.pass input (fun xs => p.code.compute (assign fn.params xs))
  runs := by
    intro cs permit s input frame
    rw [args.forward]
    have read := frame.parent name free i found
    have argv := args.runs permit frame
    cases hit : args.values input with
    | error err =>
      rw [hit] at argv
      exact Application.named_error read argv
    | ok xs =>
      rw [hit] at argv
      have size : fn.params.length ≤ xs.length := (args.size input xs hit).symm ▸ enough
      exact Application.named read argv (p.called permit whereAt s xs size)

end JsProof.JSCert.FlowBridge.CallArguments
