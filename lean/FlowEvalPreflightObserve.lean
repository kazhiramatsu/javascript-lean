import FlowEvalPreflightReport

/-!
A successful declaration is checked in its actual destination. On
failure the unchanged global and the empty creation log are checked
before the catch may update error or caught. In particular, a partial
publication on the failing paths would block the trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalPreflightComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open EvalPreflight (Scope Body Shell Destination Verdict ErrorKind Scenario State)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store declare declare_eq)
variable {s t u : State} {g h : Object} {caller direct strict : Bool} {sc : Scope} {p : Scenario}
  {d : Destination} {error : ErrorKind} {b : Body} {c : EvalResult.Completion} {v : V}


def installed (p : Scenario) (caller : Bool) (s : State) (c : EvalResult.Completion)
    (t : State) : Code Object Unit :=
  let d := p.destination caller
  require (c = .normal (EvalPreflight.value p.body.directive)) <|
    require (t.creation = some (d,"x",.undef)) <| .read fun g =>
      match d with
      | .global => require (g.own (key "x") = some (.fresh .undef)) (.done ())
      | .privateEval => require (g = s.globalObj) (.done ())
      | .caller => .blocked "unsupported caller destination"

def handle (sh : Shell) (direct : Bool) (t : State) (v : V) : Code Object Unit :=
  match sh with
  | .untouched _ => report .typeError v t (unpublished direct)
  | .catchType _ => (mark "error" v).bind fun _ => report .typeError v t (.done ())
  | .helperType _ => report .typeError v t (.done ())
  | .localThrow => report .syntaxError v t (.done ())
  | .globalCatch => (mark "caught" v).bind fun _ =>
      require (v ≠ .undef) (report .syntaxError v t (.done ()))
  | .letX _ => .blocked "unexpected catch"

def failed (sh : Shell) (direct : Bool) (s : State) (c : EvalResult.Completion)
    (t : State) : Code Object Unit :=
  match c with
  | .thrown v => .read fun g => require (g = s.globalObj) <|
    require (t.creation = none) (handle sh direct t v)
  | _ => .blocked "expected exception"

def checkSeal (sealed : Bool) (k : Code Object Unit) : Code Object Unit :=
  if sealed then .read fun g => insist (!g.extensible) <|
    require (g.own (key "nonExtensible") = some (.data (.primitive (.flag true)) true true false)) k
  else k

def observe (p : Scenario) (caller : Bool) (s : State) (c : EvalResult.Completion)
    (t : State) : Code Object Unit :=
  require (t.outer = s.outer) <| .read fun g =>
    require (g.own (key "NaN") = some EvalPreflight.nan) <|
      checkSeal p.shell.sealed <|
        match p.shell with
        | .letX _ => installed p caller s c t
        | sh => failed sh p.call.direct s c t

theorem seal_eq (sealed : Bool) (k : Code Object Unit) (g : Object) :
    store (checkSeal sealed k) g = (do
      if sealed then do
        guard (!g.extensible)
        guard (g.own (key "nonExtensible") = some (.data (.primitive (.flag true)) true true false))
      store k g) := by
  cases sealed with
  | false => rfl
  | true =>
    rw [checkSeal,ite_eq_left rfl,store_read,store_test]
    apply continue_eq
    intro _
    rw [store_require]

theorem seal_congr (sealed : Bool) (g : Object) {a b : Option Object} (eq : a = b) :
    (if sealed then do
      guard (!g.extensible)
      guard (g.own (key "nonExtensible") = some (.data (.primitive (.flag true)) true true false))
      a
    else a) =
    (if sealed then do
      guard (!g.extensible)
      guard (g.own (key "nonExtensible") = some (.data (.primitive (.flag true)) true true false))
      b
    else b) := by rw [eq]

theorem observe_eq (p : Scenario) (caller : Bool) (s : State) (c : EvalResult.Completion)
    (t : State) :
    store (observe p caller s c t) t.globalObj = EvalPreflight.observe p caller s c t := by
  rw [observe,EvalPreflight.observe,store_require]
  apply continue_eq
  intro _
  rw [store_read,store_require]
  apply continue_eq
  intro _
  rw [seal_eq]
  apply seal_congr p.shell.sealed t.globalObj
  cases p.shell
  case letX block =>
    dsimp only [Shell.sealed,installed]
    rw [store_require]
    apply continue_eq
    intro _
    rw [store_require]
    apply continue_eq
    intro _
    rw [store_read]
    cases p.destination caller with
    | caller => rfl
    | _ => rw [store_require]; rfl
  all_goals
    cases c <;> try rfl
    dsimp only [failed,handle]
    rw [store_read,store_require]
    apply continue_eq
    intro _
    rw [store_require]
    apply continue_eq
    intro _
  all_goals
    first
      | rw [report_eq,unpublished_eq]
      | rw [report_eq];rfl
      | apply store_after (mark_eq ..)
        intro g
        first
          | rw [report_eq];rfl
          | rw [store_require]
            apply continue_eq
            intro _
            rw [report_eq];rfl

end JsProof.Test262.EvalPreflightComposition
