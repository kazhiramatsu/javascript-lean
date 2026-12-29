import Test262LiteralSuperObserve

/-!
Observed phase order is a postcondition of the executable invocation. A normal return and a yielded value have distinct iterator-result tags, and checks follow the actual receiver and prototype links.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSuper
open LiteralMethod (matchesAll Probe)

inductive Seen where
  | reference | call | suspend | next | response (done : Bool)
  deriving Repr, DecidableEq

def Event.kind : Event → Seen
  | .evaluated .. => .reference
  | .called .. => .call
  | .suspended .. => .suspend
  | .request .. => .next
  | .result _ d => .response d

def order : Program → List Seen
  | .shadow true true => [.reference,.suspend,.next,.response true]
  | .shadow true false => [.suspend,.next,.reference,.response true]
  | .shadow false _ => [.reference]
  | .yieldCall .. => [.suspend,.next,.reference,.call,.response false]
  | .call .. => [.reference,.call,.call,.call]
  | .setX .. | .getX .. => [.reference,.call]

def succeeds (strict : Bool) (p : Program) :=
  (evaluate strict p).any (fun r => r.heap.extra.valid &&
    decide (r.heap.extra.trace.map Event.kind = order p) && matchesAll r.probes)

def Runs (strict : Bool) (p : Program) (r : Reading) :=
  evaluate strict p = some r ∧ r.heap.extra.valid = true ∧
    r.heap.extra.trace.map Event.kind = order p ∧ ∀ q ∈ r.probes, Probe.Holds q

theorem succeeds_iff {strict p} : succeeds strict p = true ↔ ∃ r, Runs strict p r := by
  constructor
  · intro ok
    unfold succeeds at ok
    cases ran : evaluate strict p with
    | none => rw [ran] at ok; cases ok
    | some r =>
      rw [ran,Option.any_some,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        LiteralMethod.every] at ok
      exact ⟨r,ran,ok.1.1,ok.1.2,ok.2⟩
  · rintro ⟨r,ran,valid,seq,checks⟩
    rw [succeeds,ran,Option.any_some,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      LiteralMethod.every]
    exact ⟨⟨valid,seq⟩,checks⟩

def check (p : Program) := succeeds false p && succeeds true p
def Effects (p : Program) := ∀ strict, ∃ r, Runs strict p r

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩




theorem Pass.behavior {strict source} (ok : Pass strict source) :
    ∃ ts p r, LexedWith lex strict source ts ∧ parse ts = some p ∧
      evaluate strict p = some r ∧ r.heap.extra.valid = true ∧
      r.heap.extra.trace.map Event.kind = order p ∧ ∀ q ∈ r.probes, q.Holds := by
  obtain ⟨ts,p,lexed,parsed,steps⟩ := ok
  obtain ⟨r,proof⟩ := steps strict
  exact ⟨ts,p,r,lexed,parsed,proof⟩

theorem different : order (.shadow true true) ≠ order (.shadow true false) := by decide

end JsProof.Test262.LiteralSuper
