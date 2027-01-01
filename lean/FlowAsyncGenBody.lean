import FlowAsyncGenPull
import FlowAsyncGenReply
import FlowAsyncGenClose

/-! Read one assertion at a time in the actual parameter environment.
    The count advances only after the entire body succeeds. A failed
    binding retains its updated cursor and skips all body checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def inspect (p : AsyncGen.Program) (env : Env) : AsyncGen.Assertion → Option Bool
  | .same name expected => do
    let (_, .scalar d) ← env.bindings.find? (fun pair => pair.1 == name) | none
    return Harness.same d expected
  | .free name =>
    some (!p.outer.contains name && !env.bindings.any (fun pair => pair.1 == name))

def body (p : AsyncGen.Program) (env : Env) : List AsyncGen.Assertion → Action
  | [] => .read fun w => .write {w with count := w.count+1} pull
  | a :: rest =>
    .read fun w => choose (inspect p env a) fun ok =>
      let kind := match a with | .same .. => "S" | .free _ => "R"
      .write (w.check ok kind) (if ok then body p env rest else close (some .testError))

theorem body_exact (p : AsyncGen.Program) (env : Env) (tests : List AsyncGen.Assertion) :
    Exact (body p env tests) s (AsyncGen.checks p env s tests) := by
  induction tests generalizing s with
  | nil => exact Exact.read (Exact.write pull_exact)
  | cons a rest ih =>
    rw [body.eq_def,AsyncGen.checks.eq_def]
    apply Exact.read
    apply Exact.choose
    intro ok
    apply Exact.write
    cases ok with
    | true => exact ih
    | false => exact close_exact _

def consume (p : AsyncGen.Program) : Option Item → Action
  | none => finish p.form none
  | some x => .read fun w =>
    choose (destructure 64 p.pattern x {cursor := w.cursor}) fun
      | .abrupt e env => .write {w with cursor := env.cursor} (close (some e))
      | .bound env =>
        .write {w with cursor := env.cursor} <|
          match p.body with
          | .ret => close none
          | .count tests => body p env tests

theorem consume_exact (p : AsyncGen.Program) (item : Option Item) :
    Exact (consume p item) s (AsyncGen.consume p s item) := by
  cases item with
  | none => exact finish_exact _ _
  | some x =>
    rw [consume,AsyncGen.consume]
    apply Exact.read
    apply Exact.choose
    intro bound
    cases bound with
    | abrupt => exact Exact.write (close_exact _)
    | bound env =>
      apply Exact.write
      cases p.body with
      | ret => exact close_exact _
      | count => exact body_exact _ _ _

theorem bind_failure {x : Item} {fault : Fault} {env : Env}
    (failed : destructure 64 p.pattern x {cursor := s.cursor} = some (.abrupt fault env)) :
    Runs sys (consume p (some x)) s () t ↔
      Runs sys (close (some fault)) {s with cursor := env.cursor} () t := by
  rw [consume_exact,close_exact,failed_binding _ _ _ _ _ failed]

end JsProof.Test262.AsyncGenComposition
