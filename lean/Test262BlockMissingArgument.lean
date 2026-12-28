import Test262BlockBindings
import Test262EvalLexicalSequence

/-!
The discarded lexical cell remains stored, but the ordinary identifier read is now unresolvable. Its fresh ReferenceError reaches the inner handler before invoking sameValue. The continuations for later arguments, assertion invocation and eval are not executed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockMissing
open Values (Text)
open GeneratorMeta (V key ascii num flag unpack repack)
open BlockBindings (Cmd Exec run literal restore catcher initial)
open EvalStrictness (ctor proto errorObject)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

abbrev Frame := BlockBindings.State
abbrev Finish := Option (EvalResult.Completion × EvalLexical.State)
abbrev Tail := V → EvalLexical.State → Finish

def firstArgument (s : EvalLexical.State) (strict : Bool) (name : String) (tail : Tail) :
    Finish := do
  let (out,t) ← EvalLexical.observe s strict false name
  match out with
  | .normal value => tail value t
  | abrupt => pure (abrupt,t)

theorem missing_aborts {s strict name v t}
    (read : EvalLexical.Missing s strict name v t) (tail : Tail) :
    firstArgument s strict name tail = some (.thrown v,t) :=
  repack read.thrown rfl

structure Instance (s : EvalLexical.State) (v : V) : Prop where
  callable : s.realm.functions.role ctor = .ctor
  prototype : Objects.Get GeneratorMeta.poisonCall s.realm.functions.heap ctor
    (key "prototype") (.object ctor) 1 (.normal (.object proto),s.realm.functions.heap)
  direct : ∃ i, v = .object i ∧ s.realm.functions.heap.node i = some errorObject ∧
    errorObject.prototype = some proto

structure Program where
  bound : Nat
  raised : Nat
  expected : Nat
  deriving Lean.ToExpr

def pending (caught : Bool) : Objects.Object :=
  ({} : Objects.Object).put (key "caught") (.data (flag caught) true true false)

def announce (caught : Bool) (s : Frame) : Frame :=
  let r := {s.env.realm with globals := pending caught}
  {s with env := {s.env with realm := r}}

def declare : Option Objects.Object := do
  let g ← LexicalDynamic.declare {} (key "caught") false
  AnnexEval.overwrite g "caught" (flag false)

theorem flag_updates :
    declare = some (pending false) ∧
    AnnexEval.overwrite (pending false) "caught" (flag true) = some (pending true) ∧
    AnnexEval.own (pending true) "caught" = some (flag true) :=
  ⟨rfl,rfl,rfl⟩

def enter (strict : Bool) := announce false (initial strict)

def protectedBlock (p : Program) : Cmd :=
  .scope [] (.scope [⟨"xx",false⟩]
    (.seq (.step (.init "xx" (literal (.number p.bound)))) (.step (.raise (.number p.raised)))))

def escaped (strict : Bool) (p : Program) :=
  let s := enter strict
  restore s (restore s (BlockBindings.bindValue s ⟨"xx",false⟩ (num p.bound)))

def probe (strict : Bool) (p : Program) : Frame :=
  announce true (catcher (escaped strict p) "e" (num p.raised))

theorem block_exit (strict : Bool) (p : Program) :
    Exec (protectedBlock p) (enter strict) (.thrown (num p.raised)) (escaped strict p) ∧
    (escaped strict p).env.active = [] ∧
    LexicalInit.lookup 0 (escaped strict p).env.memory = some ⟨false,.initialized (num p.bound)⟩ :=
  ⟨BlockBindings.exec_sound rfl,rfl,rfl⟩

theorem first_catch (strict : Bool) (p : Program) :
    (probe strict p).load "e" = some (num p.raised) ∧
    (probe strict p).env.realm.globals = pending true ∧
    (probe strict p).site "xx" = none :=
  ⟨rfl,rfl,rfl⟩

def checked (strict : Bool) (p : Program) :=
  let s := probe strict p
  {s with log := .compared "e" 1 (num p.raised) :: s.log}

theorem first_check {strict p} (ok : num p.raised = num p.expected) :
    (probe strict p).compare "e" (num p.expected) = some (checked strict p) := by
  have addr : (probe strict p).site "e" = some 1 := rfl
  exact repack addr (repack (first_catch strict p).1 (repack (AnnexProperty.permit ok) rfl))

def errorAt (s : Frame) : V × Frame :=
  let pair := EvalStrictness.reference s.env.realm
  (pair.1,{s with env := {s.env with realm := pair.2}})

theorem missing (strict : Bool) (p : Program) :
    let s := checked strict p
    let (v,t) := errorAt s
    EvalLexical.Missing s.env strict "xx" v t.env ∧
      Instance t.env v ∧ t.env.realm.globals = pending true := by
  dsimp only
  refine ⟨EvalLexical.missing_iff.mp rfl,⟨rfl,?_,?_⟩,rfl⟩
  · exact Objects.get_iff.mpr rfl
  · exact ⟨13,rfl,rfl,rfl⟩

end JsProof.Test262.BlockMissing
