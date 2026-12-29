import Test262StrictCallerHook
import Test262ForwardReceiverTerms

/-! A closed nest of wrappers terminates in one call to a top-level
ordinary function. Wrapper names are unique, so no intervening binding
captures the terminal call. A dynamic wrapper can only call the global
function directly and cannot carry declarations into its body. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StrictCaller

open Classes.Restricted (RestrictedKey)
open Values (Text)

inductive Entry where
  | call
  | construct
  deriving Repr, Lean.ToExpr

inductive Compiled where
  | direct
  | indirect (aliasName : String)
  | built (binding : String) (useNew : Bool)
  deriving Repr, Lean.ToExpr

def Compiled.names : Compiled → List String
  | .direct => []
  | .indirect x | .built x _ => [x]

def Compiled.code (x : String) : Compiled → BoundInvocation.Input
  | .direct | .indirect _ => [.word x,.lp,.rp,.semi]
  | .built _ _ => [.word "return",.word x,.lp,.rp,.semi]

-- Entering direct eval from the strict assertion callback preserves
-- strictness. Neither indirect eval nor Function inherits it. All three
-- still reach the same strict global function in the admitted bodies.
def Compiled.strict : Compiled → Bool
  | .direct => true
  | .indirect _ | .built _ _ => false

inductive Frame where
  | named (binding : String) (declared : Bool) (action : Entry)
  | immediate
  | constructed (result : String)
  | accessor (receiver : String) (key : Text) (literal : Bool)
      (parameter : Option String) (op : Operation)
  | dynamic (kind : Compiled) (source : Text)
  deriving Repr, Lean.ToExpr

def Frame.names : Frame → List String
  | .named x _ _ | .constructed x => [x]
  | .immediate => []
  | .accessor x _ _ arg _ => x :: arg.toList
  | .dynamic kind _ => kind.names

inductive Field where
  | restricted (key : RestrictedKey)
  | ownName
  deriving Repr, Lean.ToExpr

structure Program where
  name : String
  owner : String
  field : Field
  frames : List Frame
  target : String
  deriving Repr, Lean.ToExpr

def Program.scope (p : Program) : Bool :=
  BoundInvocation.distinct (p.name :: p.frames.flatMap Frame.names) &&
  decide (p.owner = p.name) && decide (p.target = p.name)

def Program.dynamic (p : Program) : Bool :=
  p.frames.any fun f => match f with | .dynamic .. => true | _ => false

def Compiled.parsed (kind : Compiled) (source : Text) (x : String) : Bool :=
  match ForwardReceiver.inner source with
  | none => false
  | some code => !source.contains 47 && decide (code = kind.code x)

def Compiled.Body (kind : Compiled) (source : Text) (x : String) : Prop :=
  source.contains 47 = false ∧ ∃ ts,
    Runtime.Lex.Scanned false true (source.map Char.ofNat) ts ∧
    BoundInvocation.safeReturn ts = true ∧
    ts.map Runtime.Token.lexeme = kind.code x

theorem compiled_body {kind : Compiled} {source : Text} {x}
    (ok : kind.parsed source x = true) : kind.Body source x := by
  unfold Compiled.parsed at ok
  cases scan : ForwardReceiver.inner source with
  | none => rw [scan] at ok; cases ok
  | some code =>
    rw [scan] at ok
    obtain ⟨safe,eq⟩ := Bool.and_eq_true_iff.mp ok
    rw [of_decide_eq_true eq] at scan
    rw [Bool.not_eq_true'] at safe
    exact ⟨safe,ForwardReceiver.restored scan⟩

end JsProof.Test262.StrictCaller
