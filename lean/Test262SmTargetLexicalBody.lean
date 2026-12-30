import Test262SmTargetLexicalOutside

/-!
Each probe uses the unchanged captured frame. Consecutive probes use disjoint private arrow slots. Eval returning an arrow is distinct from eval returning a value, including the case where the result is called immediately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetLexical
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

open SmSuperDispatch (number)
open SmTargetCall (target same counter loopHead world proto current expected Rounds)
open CallTarget (Frame getNewTarget)

def Probe.accept : Probe → Bool
  | .local | .immediate => true
  | .direct s | .throughArrow s => decide (kind 12 s = some .value)
  | .callResult s => decide (kind 12 s = some .closure)

def Legal : Probe → Prop
  | .local | .immediate => True
  | .direct s | .throughArrow s => Route 12 s .value
  | .callResult s => Route 12 s .closure

theorem accept_iff {p} : Probe.accept p = true ↔ Legal p := by
  cases p with
  | «local» | immediate => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | _ => exact decide_eq_true_iff.trans kind_iff

inductive Compared (strict : Bool) (s : Capture) (expected : V) : Probe → Prop
  | localValue : s.read = some expected → Compared strict s expected .local
  | immediate : s.inside.read = some expected → Compared strict s expected .immediate
  | direct : Performed 11 strict code s expected → Compared strict s expected (.direct code)
  | arrow : Performed 11 strict code s.inside expected → Compared strict s expected (.throughArrow code)
  | called : Performed 11 strict code s (.object s.arrowId) → s.inside.inside.read = some expected →
      Compared strict s expected (.callResult code)

theorem performed {input k} (route : Route 12 input k) (s : Capture) (strict : Bool) :
    Performed 11 strict input s (k.answer s) := by
  obtain ⟨n,limit,run⟩ := (route.effective s strict).2
  have eq : 11 = n := Nat.succ.inj limit
  cases eq
  exact run

theorem Legal.observation {p} (law : Legal p) (s : Capture) (strict : Bool) :
    Compared strict s s.frame.value p := by
  cases p with
  | «local» => exact .localValue (captured _)
  | immediate => exact .immediate (captured _)
  | direct => exact .direct (performed (k:=.value) law _ _)
  | throughArrow => exact .arrow (performed (k:=.value) law _ _)
  | callResult => exact .called (performed (k:=.closure) law _ _) (captured _)

def accepted : List Probe → Bool
  | [] => true
  | p::ps => p.accept && accepted ps

inductive Observations (strict : Bool) : Capture → V → List Probe → Prop
  | done : Observations strict s want []
  | next : Compared strict s want p → Observations strict {s with arrowId := s.arrowId+1} want ps →
      Observations strict s want (p::ps)

inductive Body : List Probe → Prop
  | done : Body []
  | next : Legal p → Body ps → Body (p::ps)

theorem accepted_iff {ps} : accepted ps = true ↔ Body ps := by
  induction ps with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons p ps ih =>
    rw [accepted,Bool.and_eq_true_iff,accept_iff,ih]
    exact ⟨fun valid => .next valid.1 valid.2,fun ok => by
      cases ok with | next first rest => exact ⟨first,rest⟩⟩

theorem Body.observes {ps} (ok : Body ps) (s : Capture) (strict : Bool) :
    Observations strict s s.frame.value ps := by
  induction ok generalizing s with
  | done => exact .done
  | next law _ ih => exact .next (law.observation s strict) (ih {s with arrowId := s.arrowId+1})

end JsProof.Test262.SmTargetLexical
