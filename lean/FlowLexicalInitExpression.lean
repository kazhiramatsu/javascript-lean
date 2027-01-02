import FlowLexicalInitAccess
import Test262LexicalInitEval

/-!
Read or assign through the selected cell. Addition runs only on normal
completion, with the shared binary64 arithmetic of the source model.
A captured closure uses its original lexical chain and the current store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalInitComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open LexicalInit (Chain Store Site Fault Access Exit)
variable {s t u : Store} {caller strict : Bool} {v : V}
  {k : Site} {chain : Chain} {op : Access} {result : LexicalInit.Exit}

open LexicalInit (Expression Closure plusOne Body)
variable {e : Expression} {f : Closure} {fixed : Bool}


def post (e : Expression) : LexicalInit.Exit → Code Store LexicalInit.Exit
  | .error fault => .done (.error fault)
  | .ok val =>
    match e with
    | .plus => fetch (plusOne val) fun z => .done (.ok z)
    | .identifier | .assign => .done (.ok val)

theorem post_eq (e : Expression) (r : LexicalInit.Exit) (s : Store) :
    effect (post e r) s = LexicalInit.applyValue e (r,s) := by
  cases r with
  | error => rfl
  | ok v =>
    cases e with
    | plus => exact Flow.Linear.lookup (B := LexicalInit.Exit) (plusOne v) (fun z => .done (.ok z)) s
    | identifier | assign => rfl

def evaluate (strict : Bool) (chain : Chain) (e : Expression) : Code Store LexicalInit.Exit :=
  (access strict chain e.op).bind (post e)

theorem evaluate_eq (strict : Bool) (chain : Chain) (e : Expression) (s : Store) :
    effect (evaluate strict chain e) s = LexicalInit.evaluate strict chain e s := by
  rw [evaluate,sequence,access_eq,LexicalInit.evaluate]
  apply continue_eq
  rintro ⟨r,t⟩; exact post_eq e r t

theorem evaluate_iff : Trace (evaluate strict chain e) s result t ↔
    LexicalInit.evaluate strict chain e s = some (result,t) := by
  rw [Trace,trace_iff,evaluate_eq]

def call (f : Closure) : Code Store LexicalInit.Exit :=
  (evaluate f.strict (none :: f.captured) f.body.code).bind fun exit =>
    match exit,f.body with
    | .ok _,.setter => .done (.ok .undef)
    | _,_ => .done exit

theorem call_eq (f : Closure) (s : Store) :
    effect (call f) s = f.call s := by
  rw [call,sequence,evaluate_eq,Closure.call]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r <;> cases f.body <;> rfl

theorem call_iff : Trace (call f) s result t ↔ f.call s = some (result,t) := by
  rw [Trace,trace_iff,call_eq]

theorem captured (hit : AsyncNamedScope.get f.captured = some k)
    (tdz : LexicalInit.lookup k s = some ⟨fixed,.tdz⟩) :
    Trace (call f) s (.error (.temporal k)) s :=
  call_iff.mpr (LexicalInit.captured hit tdz)

theorem closure_read {w : V} (hit : AsyncNamedScope.get chain = some k)
    (init : LexicalInit.lookup k s = some ⟨fixed,.initialized v⟩)
    (sum : plusOne v = some w) (strict : Bool) :
    Trace (call ⟨chain,strict,.getter⟩) s (.ok w) s :=
  call_iff.mpr (LexicalInit.reading hit init sum strict)

theorem closure_write (hit : AsyncNamedScope.get chain = some k)
    (init : LexicalInit.lookup k s = some ⟨false,.initialized v⟩) (strict : Bool) :
    Trace (call ⟨chain,strict,.setter⟩) s (.ok .undef)
      (LexicalInit.initialized k false (num 1) s) :=
  call_iff.mpr (LexicalInit.writing hit init strict)

end JsProof.Test262.LexicalInitComposition
