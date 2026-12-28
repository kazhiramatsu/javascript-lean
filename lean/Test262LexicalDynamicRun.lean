import Test262LexicalDynamicCall

/-!
The global projection includes the eval alias, generated function identity, visible arguments property and the descriptor flags. A strict failing nested declaration reaches the expected SyntaxError through the caught branch alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalDynamic
open Objects
open GeneratorMeta (key num unpack repack)

inductive Mode where
  | both | strict | direct | names
  deriving Repr, DecidableEq, Lean.ToExpr

def allowed : Mode → Bool → Bool
  | .both,_ | .strict,true | .direct,false | .names,false => true
  | _,_ => false

inductive Program where
  | indirect (act : Statement)
  | caught (name : Restricted)
  | createdOnly (name : Restricted)
  | called (name : Restricted) (n : Nat)
  | direct
  | hoisted (name : Restricted)
  | ordinary
  deriving Repr, DecidableEq, Lean.ToExpr

def family : Program → Mode
  | .indirect _ | .caught _ | .createdOnly _ => .both
  | .called _ _ => .strict
  | .direct => .direct
  | .hoisted _ | .ordinary => .names

structure Observation where
  value : Objects.Value
  state : Frame
  function : Option Object
  checks : Nat
  deriving Repr, DecidableEq

def install (name : String) (v : Objects.Value) : Option Object := do
  let g ← declare freshRealm (key name) false
  put g (key name) v

def alias (name : String) : Option Object := do
  let some (.data v _ _ _) := freshRealm.own (key "eval") | none
  let g ← install name v
  let some (.data f _ _ _) := g.own (key name) | none
  guard (f = intrinsic)
  pure g

def make (caller : Bool) (b : Body) : Option Generated :=
  (construct caller b).toOption

def run (caller : Bool) : Program → Option Observation
  | .indirect a => do
    let g ← alias "s"
    let (.normal v,t) ← perform false caller ⟨false,a⟩ ⟨g,none⟩ | none
    pure ⟨v,t,none,0⟩
  | .caught x => do
    let g ← alias "indirectEval"
    let (.syntaxError,t) ← perform false caller ⟨true,.bare x⟩ ⟨g,none⟩ | none
    pure ⟨.undef,t,none,1⟩
  | .createdOnly x => do
    let f ← make caller ⟨false,.bare x⟩
    pure ⟨created,⟨freshRealm,none⟩,some f.metadata,0⟩
  | .called x n => do
    let f ← make caller ⟨false,.assign x n⟩
    let g ← install "f" created
    let (.ok v,t) ← invoke f.body.statement g | none
    pure ⟨v,t,some f.metadata,0⟩
  | .direct => do
    let g ← install "testcase" created
    let (.ok v,t) ← ReturnFlow.invoke .undef
      (directBody caller ⟨false,.bare .arguments⟩) ⟨g,some mapped⟩ | none
    pure ⟨v,t,some (callable "testcase"),0⟩
  | .hoisted x => do
    guard (!caller)
    let t ← bindVar ⟨freshRealm,none⟩ x false
    pure ⟨.undef,t,none,0⟩
  | .ordinary => do
    guard (!caller)
    let g ← install "f" created
    pure ⟨.undef,⟨g,none⟩,some (callable "f"),0⟩

def named (name : String) (v : Objects.Value) :=
  freshRealm.put (key name) (.data v true true false)

def globalAfter (g : Object) : Statement → Object
  | .bare .evaluator => g
  | .bare .arguments => g.put (key "arguments") (.fresh .undef)
  | .assign .evaluator n => g.put (key "eval") (.data (num n) true false true)
  | .assign .arguments n => g.put (key "arguments") (.fresh (num n))

def imported : Statement → Objects.Value
  | .bare _ => .undef
  | .assign _ n => num n

def required : Program → Observation
  | .indirect a =>
    ⟨imported a,⟨globalAfter (named "s" intrinsic) a,none⟩,none,0⟩
  | .caught _ =>
    ⟨.undef,⟨named "indirectEval" intrinsic,none⟩,none,1⟩
  | .createdOnly _ =>
    ⟨created,⟨freshRealm,none⟩,some (callable "anonymous"),0⟩
  | .called .arguments n =>
    ⟨.undef,⟨named "f" created,some (num n)⟩,some (callable "anonymous"),0⟩
  | .called .evaluator n =>
    ⟨.undef,⟨globalAfter (named "f" created) (.assign .evaluator n),some mapped⟩,
      some (callable "anonymous"),0⟩
  | .direct =>
    ⟨.undef,⟨named "testcase" created,some mapped⟩,some (callable "testcase"),0⟩
  | .hoisted .arguments => ⟨.undef,⟨named "arguments" .undef,none⟩,none,0⟩
  | .hoisted .evaluator => ⟨.undef,⟨freshRealm,none⟩,none,0⟩
  | .ordinary => ⟨.undef,⟨named "f" created,none⟩,some (callable "f"),0⟩

def checkAt (strict : Bool) (p : Program) : Bool :=
  !allowed (family p) strict || decide (run strict p = some (required p))

def check (p : Program) : Bool := checkAt false p && checkAt true p

def Observed (p : Program) : Prop :=
  ∀ strict, allowed (family p) strict = true → run strict p = some (required p)

theorem checkAt_iff {strict p} : checkAt strict p = true ↔
    (allowed (family p) strict = true → run strict p = some (required p)) := by
  rw [checkAt]
  cases allowed (family p) strict <;> simp only [Bool.not_false,Bool.true_or,
    Bool.not_true,Bool.false_or,decide_eq_true_eq]
  · exact ⟨fun _ h => False.elim (Bool.false_ne_true h),fun _ => True.intro⟩
  · exact ⟨fun h _ => h,fun h => h True.intro⟩

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true,checkAt_iff,checkAt_iff]
  constructor
  · rintro ⟨f,t⟩ strict
    cases strict
    · exact f
    · exact t
  · exact fun h => ⟨h false,h true⟩

end JsProof.Test262.LexicalDynamic
