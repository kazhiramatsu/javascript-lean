import JFlowBlocks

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
  needs : Contracts → Heap → InputsByName → Prop
  covered : ∀ {cs}, Permitted m cs → ∀ h input, needs cs h input
  runs : ∀ {cs s input}, needs cs s.heap input → Local m s keys input →
    Runs (guarded m cs) (arguments m es) s (project (values input)) s
  required : ∀ {cs s input out t}, Local m s keys input →
    Runs (guarded m cs) (arguments m es) s out t → needs cs s.heap input

def empty : Vector m keys [] where
  values _ := .ok []
  pass _ k := k []
  forward := by intro _ _; rfl
  size := by intro _ _ eq; cases eq; rfl
  needs _ _ _ := True
  covered := by intro _ _ _ _; trivial
  required := by intro _ _ _ _ _ _ _; trivial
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
  needs cs h f := a.needs cs h f ∧ after (a.compute f) (fun _ => b.needs cs h f)
  covered := by
    intro cs ok h f
    exact ⟨a.covered ok h f,after_iff.mpr (fun _ _ => b.covered ok h f)⟩
  runs := by
    intro cs s f gate frame
    have one := a.runs gate.1 frame
    cases h : a.compute f with
    | error err =>
      rw [h] at one
      exact Application.first_error one
    | ok x =>
      rw [h] at one
      have more := b.runs (after_iff.mp gate.2 x h) frame
      cases k : b.values f with
      | error err =>
        rw [k] at more
        exact Application.later_error one more
      | ok ys =>
        rw [k] at more
        exact Runs.argumentsCons one more
  required := by
    intro cs s f out t frame ran
    rw [arguments] at ran
    obtain ⟨_,_,first⟩ := Application.prefix_run ran
    have gate := a.required frame first
    refine ⟨gate,after_iff.mpr ?_⟩
    intro x hit
    have head := a.runs gate frame
    rw [hit] at head
    obtain ⟨_,_,rest⟩ := Application.prefix_run ((Application.next_iff head).mp ran)
    exact b.required frame rest

def gather (read : (e : Flow.Expr) → Option (Calculation m keys e)) :
    (es : List Flow.Expr) → Option (Vector m keys es)
  | [] => some empty
  | e::es => do return cons (← read e) (← gather read es)

structure Procedure (m : Module) (fn : Flow.Decl) where
  distinct : fn.params.Nodup
  code : Blocks.Program m fn.params fn.body

theorem Procedure.enter (p : Procedure m fn)
    (h : Heap) (r : Val) (input : InputsByName) (extra : List Val)
    (legal : p.code.needs cs h input) :
    let s := Certificate.entry fn h r (Arguments.pack fn.params input ++ extra)
    ∃ t, Runs (guarded m cs) (body m fn.body) s (Exponent.result (p.code.compute input)) t ∧
      t.heap = h :=
  p.code.body (s := Certificate.entry fn h r (Arguments.pack fn.params input ++ extra))
    legal (Bindings.initial m fn h r input extra)

theorem Procedure.required (p : Procedure m fn)
    {h : Heap} {r : Val} {input : InputsByName} {extra : List Val} {out : Reply} {last : World}
    (ran : Runs (guarded m cs) (body m fn.body)
      (Certificate.entry fn h r (Arguments.pack fn.params input ++ extra)) out last) :
    p.code.needs cs h input :=
  p.code.required_body (s := Certificate.entry fn h r (Arguments.pack fn.params input ++ extra))
    (Bindings.initial m fn h r input extra) ran

theorem Procedure.runs (p : Procedure m fn) (permit : Permitted m cs)
    (h : Heap) (r : Val) (input : InputsByName) (extra : List Val) :
    let s := Certificate.entry fn h r (Arguments.pack fn.params input ++ extra)
    ∃ t, Runs (guarded m cs) (body m fn.body) s (Exponent.result (p.code.compute input)) t ∧
      t.heap = h :=
  p.enter _ _ _ _ (p.code.covered permit h input)

def Allowed (p : Procedure m fn) (cs : Contracts) (h : Heap) (i : Nat) (xs : List Int) : Prop :=
  Access cs h i fn.name xs ∧ p.code.needs cs h (assign fn.params xs)

theorem Procedure.permitted (p : Procedure m fn) (gate : Permitted m cs)
    (whereAt : Module.functionAt m i = some fn) (h : Heap) (xs : List Int)
    (size : fn.params.length ≤ xs.length) :
    Allowed p cs h i xs := by
  refine ⟨(access_iff (s := ⟨h,[],.undef⟩) whereAt).mpr ?_,p.code.covered gate _ _⟩
  rw [← packed p.distinct size]
  exact gate i fn whereAt _ _ _

theorem Procedure.called (p : Procedure m fn)
    (whereAt : Module.functionAt m i = some fn) (s : World) (xs : List Int)
    (size : fn.params.length ≤ xs.length) (ok : Allowed p cs s.heap i xs) :
    Runs (guarded m cs) (.send (.invoke i .undef (xs.map big))) s
      (Exponent.result (p.code.compute (assign fn.params xs))) s := by
  obtain ⟨t,ran,same⟩ := p.enter s.heap .undef _ ((xs.drop fn.params.length).map big) ok.2
  rw [packed p.distinct size] at ran
  have step := Application.invoke whereAt ((access_iff (s := s) whereAt).mp ok.1) ran
  rw [same] at step
  exact step

theorem Procedure.allowed (p : Procedure m fn)
    (whereAt : Module.functionAt m i = some fn) {s t : World} {xs : List Int} {r : Reply}
    (size : fn.params.length ≤ xs.length)
    (step : Runs (guarded m cs) (.send (.invoke i .undef (xs.map big))) s r t) :
    Allowed p cs s.heap i xs := by
  refine ⟨(access_iff (s := s) whereAt).mpr (Runs.send_iff.mp step).1,?_⟩
  obtain ⟨_,_,inside⟩ := Application.invoked_prefix whereAt step
  rw [← packed p.distinct size] at inside
  exact p.required inside

def call (free : name ∉ keys) (found : Module.resolve m name = some i)
    (whereAt : Module.functionAt m i = some fn) (p : Procedure m fn)
    (args : Vector m keys es) (enough : fn.params.length ≤ es.length) :
    Calculation m keys (.call (.ident name) es) where
  compute input := args.pass input (fun xs => p.code.compute (assign fn.params xs))
  needs cs h f := args.needs cs h f ∧ after (args.values f) (Allowed p cs h i)
  covered := by
    intro cs gate h f
    refine ⟨args.covered gate h f,after_iff.mpr ?_⟩
    intro xs hit
    exact p.permitted gate whereAt h xs ((args.size f xs hit).symm ▸ enough)
  runs := by
    intro cs s input gate frame
    rw [args.forward]
    have read := frame.parent name free i found
    have argv := args.runs gate.1 frame
    cases hit : args.values input with
    | error err =>
      rw [hit] at argv
      exact Application.named_error read argv
    | ok xs =>
      rw [hit] at argv
      have size : fn.params.length ≤ xs.length := (args.size input xs hit).symm ▸ enough
      exact Application.named read argv (p.called whereAt s xs size (after_iff.mp gate.2 xs hit))
  required := by
    intro cs s input out t frame ran
    have read := frame.parent name free i found
    have step := Application.named_prefix read ran
    obtain ⟨_,_,prefixRun⟩ := Application.prefix_run step
    have legal := args.required frame prefixRun
    refine ⟨legal,after_iff.mpr ?_⟩
    intro xs hit
    have size : fn.params.length ≤ xs.length := (args.size input xs hit).symm ▸ enough
    have argv := args.runs legal frame
    rw [hit] at argv
    exact p.allowed whereAt size ((Application.next_iff argv).mp step)

end JsProof.JSCert.FlowBridge.CallArguments
