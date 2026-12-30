import Test262SmFieldBindingCases

/-!
Separate whole-script profiles enforce the string-compilation policy for every block. All accepted Scripts are nonempty by construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFieldBinding
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

-- The no-eval profile cannot smuggle in even one direct eval, and the
-- eval profile must actually carry a Script in every case.
def approved (dynamic : Bool) : Program → Bool
  | [] => true
  | c::cs => decide (c.term.dynamic = dynamic) && (c.accept && approved dynamic cs)

inductive Runs (dynamic : Bool) : Program → Prop where
  | nil : Runs dynamic []
  | more : c.term.dynamic = dynamic → CheckedCase c → Runs dynamic cs → Runs dynamic (c::cs)

theorem approved_iff {p dynamic} : approved dynamic p = true ↔ Runs dynamic p := by
  induction p with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons c cs ih =>
    rw [approved,Bool.and_eq_true_iff,decide_eq_true_iff,Bool.and_eq_true_iff,accept_iff,ih]
    constructor
    · exact fun ok => .more ok.1 ok.2.1 ok.2.2
    · intro h
      cases h with | more term run rest => exact ⟨term,run,rest⟩

theorem Runs.each {p dynamic} (ok : Runs dynamic p) {c} (member : c ∈ p) :
    c.term.dynamic = dynamic ∧ CheckedCase c := by
  induction ok with
  | nil => cases member
  | more dynamic checked _ ih =>
    cases member with
    | head => exact ⟨dynamic,checked⟩
    | tail _ m => exact ih m

def Pass (dynamic : Bool) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs dynamic p

theorem verified {dynamic : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved dynamic p = true) (strict : Bool) :
    Pass dynamic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass dynamic strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved dynamic p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmFieldBinding
