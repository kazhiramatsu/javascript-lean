import Test262SymbolRepresentation

/-! Observations resolve against the journal at the time of the
operation. Each can be replayed with arbitrary pre-existing keys or
other anonymous symbols in the same agent. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolRegistryScript
open Symbols Objects
open Values (Text)

inductive Observation where
  | key (s : Token) (result : Option Text)
  | description (s : Token) (result : Option Text)
  | equality (s t : Token) (result : Bool)

def Observation.valid (hist : Journal) : Observation → Bool
  | .key s r => s.known hist && decide (s.key = r)
  | .description s r => s.known hist && decide (s.description = r)
  | .equality s t r => (s.known hist && t.known hist) && decide (decide (s = t) = r)

def Observation.Agrees (h : Pool) : Observation → Prop
  | .key s r => ∃ i, s.resolve h = some i ∧ keyFor h i = r
  | .description s r => ∃ i, s.resolve h = some i ∧ Symbols.description h i = r
  | .equality s t r => ∃ i j, s.resolve h = some i ∧ t.resolve h = some j ∧
    Properties.same (.symbol i) (.symbol j) = r

theorem agrees {o : Observation} (prior : Pool) (ok : o.valid hist = true) :
    o.Agrees (replay prior hist) := by
  cases o with
  | key s r =>
    rw [Observation.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,hit⟩ := token_available prior ok.1
    exact ⟨i,hit,(resolved_key hit).trans ok.2⟩
  | description s r =>
    rw [Observation.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,hit⟩ := token_available prior ok.1
    exact ⟨i,hit,(resolved_description hit).trans ok.2⟩
  | equality s t r =>
    rw [Observation.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,left⟩ := token_available prior ok.1.1
    obtain ⟨j,right⟩ := token_available prior ok.1.2
    refine ⟨i,j,left,right,?_⟩
    rw [← ok.2]
    by_cases same : s = t
    · exact ((resolved_same left right).mpr same).trans (decide_eq_true same).symm
    · exact (Bool.eq_false_iff.mpr fun eq => same ((resolved_same left right).mp eq)).trans
        (decide_eq_false same).symm

structure Entry where
  journal : Journal
  operation : Observation

def Entry.valid (e : Entry) := e.operation.valid e.journal

def Entry.Agrees (prior : Pool) (e : Entry) :=
  Interprets prior e.journal ∧ e.operation.Agrees (replay prior e.journal)

theorem replay_all {entries : List Entry} (earlier : Earlier prior) (ok : entries.all Entry.valid = true) :
    BigIntMethod.Visits (Entry.Agrees prior) entries :=
  BigIntMethod.all (fun _ good => ⟨interprets earlier _,agrees prior good⟩) ok

inductive Hook where
  | text (s : Text)
  | throwError
  deriving Repr, Lean.ToExpr

-- Only the supplied toString property and the absence of an inherited
-- @@toPrimitive can be observed. Method and error identities are local
-- to this heap projection and never escape it.
def holder : Heap Unit :=
  ⟨[{properties := [(Conversion.toStringKey,.data (.object 1) true true true)]},{},{}],()⟩

def Hook.result : Hook → Objects.Completion Objects.Value
  | .text t => .normal (.primitive (.text t))
  | .throwError => .throwValue (.object 2)

def operations (hook : Hook) : Conversion.Operations Unit where
  get h i k := Objects.get (fun _ _ _ t => (.typeError,t)) h i k (.object i) 1
  callable _ m := decide (m = .object 1)
  call h m x xs := match m,x,xs with
    | .object 1,.object 0,[] => some (hook.result,h)
    | _,_,_ => none

theorem hook_result (hook : Hook) :
    Conversion.Exotic.Converts (operations hook) Constant.toPrimitive.id holder (some .string)
      (.object 0) (hook.result,holder) :=
  Conversion.Exotic.run_iff.mp (by cases hook <;> rfl)

end JsProof.Test262.SymbolRegistryScript
