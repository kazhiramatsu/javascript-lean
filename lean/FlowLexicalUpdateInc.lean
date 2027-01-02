import FlowLexicalInitAttempt
import Test262LexicalUpdateInc

/-!
A postfix update reads the binding, converts, adds, and only then
attempts the write. On success it returns the pre-increment number.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open LexicalInit (Site Store Chain)
open LexicalInitComposition (access access_eq reserve install install_eq)
open ForOf.Lexical (Atom num)
open LexicalUpdate (active numeric Computes)
variable {i : Site} {env : Chain} {s t : Store}


def post (strict : Bool) (env : Chain) : Code Store LexicalInit.Exit :=
  (access strict env .read).bind fun
    | .error fault => .done (.error fault)
    | .ok x => fetch (numeric x) fun n =>
      fetch (LexicalInit.plusOne (.primitive (.number n))) fun next =>
      (access strict env (.write next)).bind fun
        | .error fault => .done (.error fault)
        | .ok _ => .done (.ok (.primitive (.number n)))

theorem post_eq (strict : Bool) (env : Chain) (s : Store) :
    effect (post strict env) s = LexicalUpdate.post strict env s := by
  rw [post,sequence,access_eq,LexicalUpdate.post]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | error => rfl
  | ok x =>
    apply lookup_eq
    intro n
    apply lookup_eq
    intro next
    rw [sequence,access_eq]
    apply continue_eq
    rintro ⟨out,u⟩
    cases out <;> rfl

theorem post_iff {strict : Bool} {r : LexicalInit.Exit} :
    Trace (post strict env) s r t ↔ LexicalUpdate.post strict env s = some (r,t) := by
  rw [Trace,trace_iff,post_eq]

theorem immutable (i : Site) (env : Chain) (s : Store) (strict : Bool) (v : Atom) :
    let start := active i true v s
    Trace (post strict (LexicalInit.bind i true env)) start (.error (.immutable i)) start ↔
      Computes v := post_iff.trans (LexicalUpdate.immutable ..)

def activate (i : Site) (x : Atom) : Code Store Unit :=
  (reserve i true).bind fun _ => install i x

theorem activate_eq (i : Site) (x : Atom) (s : Store) :
    store (activate i x) s = LexicalInit.install i x (LexicalInit.reserve i true s) := by
  rw [activate,store_then,reserve,modify_eq]
  exact install_eq ..

end JsProof.Test262.LexicalUpdateComposition
