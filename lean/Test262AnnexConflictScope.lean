import Test262AnnexConflictPolicy
import Test262AnnexCatchSources
import Test262TryLoopTrace

/-!
The guard suppresses the extra variable binding. It does not suppress the inner lexical function. Allocate the ordinary function, shadow the enclosing cell during the block, and restore that outer chain on exit. Missing uses actual identifier resolution, GetValue and error prototype checking in the observer projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexConflict
open AnnexEval (State Home V Form Literal enter allocate)
open GeneratorMeta (num str key ascii)
open Objects.Compound
open Values (Text)

inductive Site where
  | block (n : Nat)
  | enumeration | iteration | counted | selection | caught
  deriving Lean.ToExpr

def Site.boundary : Site → Boundary
  | .block _ => .blockLet
  | .enumeration => .forIn
  | .iteration => .forOf
  | .counted => .forLet
  | .selection => .switchLet
  | .caught => .patternCatch

theorem constrained (site : Site) : site.boundary.constrains = true := by
  cases site <;> rfl

def Site.binding : Site → V
  | .block n => num n
  | .enumeration => str "key"
  | .iteration => num 0
  | .counted | .selection | .caught => .undef

structure Inner where
  env : List V
  state : State

def shadow (b : Literal) (s : Inner) : Inner :=
  let localF := enter s.state b
  ⟨localF.localF::s.env,localF.state⟩

def leave (s : Inner) : Inner := {s with env := s.env.tail}

def after (s : State) := (enter s .undef).state

theorem shadowed (s : Inner) (v : Literal) :
    (shadow v s).env.head? = some (enter s.state v).localF ∧
    AnnexEval.invoke (shadow v s).state (enter s.state v).localF = some v.value ∧
    (leave (shadow v s)).env = s.env ∧
    (shadow v s).state.globals = s.state.globals ∧
    (shadow v s).state.locals = s.state.locals :=
  ⟨rfl,AnnexEval.newly_callable s.state v,rfl,rfl,rfl⟩

def lexicalBody (site : Site) (form : Form) (s : State) : Option State := do
  guard (!permitted .f [⟨site.boundary,.f⟩])
  let some .f := form.selected | none
  let outer := Inner.mk [site.binding] s
  let out := leave (shadow .undef outer)
  guard (out.env.head? = some site.binding)
  pure (leave out).state

theorem lexical_step (site form s) :
    lexicalBody site form s = some (after s) := by
  refine GeneratorMeta.repack (x := ()) ?_ ?_
  · rw [pattern_blocks _ (constrained site)]
    rfl
  · dsimp only
    rw [AnnexEval.selects]
    exact (GeneratorMeta.repack (x := ()) (by
      unfold guard
      rw [ite_eq_left (show (leave (shadow .undef ⟨[site.binding],s⟩)).env.head? =
        some site.binding from rfl)]
      rfl) rfl)

def exposed (s : State) : TryCatch.World :=
  let localF := match s.locals.main with
    | some v => [("f",v)]
    | none => []
  TryCatch.realm s.globals.properties localF {prototype := some 0}

/-- The pair of probes differentiates an unresolved identifier from
a bound undefined, a TDZ or a getter throwing the wrong exception. -/
structure Missing (s : State) : Prop where
  unresolved : Env.resolve (TryCatch.context false "f") (exposed s) TryCatch.scopes =
    some (.normal none,exposed s)
  throws : TryCatch.read false "f" (exposed s) = some (.thrown (.object 5),exposed s)
  reference : TryCatch.referenceCheck (exposed s) (.object 5) = some true

theorem fresh : Missing {} := ⟨rfl,rfl,rfl⟩

theorem unbound (home form) : Missing (start home form) := by
  unfold start
  cases home <;> cases alternate form <;> exact ⟨rfl,rfl,rfl⟩

theorem remains {s} (missing : Missing s) : Missing (after s) :=
  ⟨missing.unresolved,missing.throws,missing.reference⟩

end JsProof.Test262.AnnexConflict
