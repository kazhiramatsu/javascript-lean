import Test262ChainKeyRealm

/-!
Whole-program execution rejects unknown and abrupt results. Successful operations expose exact receiver-preserving Runs and the state between probes, assignments and closure creation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainKey
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (State World fetch put fresh record initial keyOf data writeNew Ops Link run Runs run_iff)

structure Query where
  base : String
  links : List Part
  expected : Datum
  message : Option Text
  deriving Lean.ToExpr

inductive Operation where
  | test (probe : Query)
  | assign (name : String) (value : Nat)
  | arrow
  deriving Lean.ToExpr

structure Program where
  setup : Setup
  actions : List Operation
  deriving Lean.ToExpr

def probe (h : World) (q : Query) : Option World := do
  let base ← fetch h q.base
  let (.normal actual,u) ← run ops h (.value base) q.links | none
  guard (actual = .primitive q.expected)
  pure u

def step (h : World) : Operation → Option World
  | .test q => probe h q
  | .assign name v => assign h "obj" (.lit (.text (ascii name))) (num v)
  | .arrow => some (declareArrow h)

inductive Done : World → Operation → World → Prop where
  | test {q : Query} (base : fetch h q.base = some v)
      (chain : Runs ops h (.value v) q.links (.normal (.primitive q.expected),u)) :
      Done h (.test q) u
  | assign (placed : assign h "obj" (.lit (.text (ascii name))) (num v) = some u) :
      Done h (.assign name v) u
  | arrow : Done h .arrow (declareArrow h)

theorem step_iff {h op t} : step h op = some t ↔ Done h op t := by
  constructor
  · intro ok
    cases op with
    | arrow => cases ok; exact .arrow
    | assign _ _ => exact .assign ok
    | test q =>
      obtain ⟨v,base,ok⟩ := unpack ok
      obtain ⟨⟨c,u⟩,ran,ok⟩ := unpack ok
      cases c with
      | typeError | throwValue => cases ok
      | normal actual =>
        obtain ⟨_,g,eq⟩ := unpack ok
        cases eq
        have equal : actual = .primitive q.expected := allowed g
        rw [equal] at ran
        exact .test base (run_iff.mp ran)
  · intro ok
    cases ok with
    | arrow => rfl
    | assign p => exact p
    | test base ok =>
      exact repack base (repack (run_iff.mpr ok) (repack (permit rfl) rfl))

def execute (h : World) : List Operation → Option World
  | [] => some h
  | a::as => do execute (← step h a) as

inductive Sequence : World → List Operation → World → Prop where
  | nil : Sequence h [] h
  | cons (op : Done h a t) (rest : Sequence t as u) : Sequence h (a::as) u

theorem execute_iff {h acts t} : execute h acts = some t ↔ Sequence h acts t := by
  induction acts generalizing h t with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro ok; cases ok; rfl
  | cons a as ih =>
    constructor
    · intro ok
      obtain ⟨u,one,rest⟩ := unpack ok
      exact .cons (step_iff.mp one) (ih.mp rest)
    · intro ok
      cases ok with
      | cons op rest => exact repack (step_iff.mpr op) (ih.mpr rest)

/-- Mixed probes log the call to the closure first, then a property
call with receiver obj. No other calls can appear in the trace. -/
def mixedEvents : List ChainFlow.Event → Bool
  | [.call 5 (.object 7) [_],.call 8 (.primitive .undef) [_,_]] => true
  | _ => false

def observed (s : Setup) (t : World) : Bool :=
  match s with
  | .mixed .. => decide (t.nodes.length = 9) && mixedEvents t.extra.events
  | .computed .. => decide (t.nodes.length = 6) && t.extra.events.isEmpty
  | .escaped .. => decide (t.nodes.length = 5) && t.extra.events.isEmpty

def check (p : Program) :=
  match (prepare p.setup).bind (fun h => execute h p.actions) with
  | some t => observed p.setup t
  | none => false

def Effects (_strict : Bool) (p : Program) : Prop :=
  ∃ h t, prepare p.setup = some h ∧ Sequence h p.actions t ∧ observed p.setup t = true

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Effects strict p := by
  constructor
  · intro ok
    unfold check at ok
    cases done : (prepare p.setup).bind (fun h => execute h p.actions) with
    | none => rw [done] at ok; cases ok
    | some t =>
      rw [done] at ok
      obtain ⟨h,init,rest⟩ := unpack done
      exact ⟨h,t,init,execute_iff.mp rest,ok⟩
  · rintro ⟨h,t,init,history,trace⟩
    have done : (prepare p.setup).bind (fun h => execute h p.actions) = some t :=
      repack init (execute_iff.mpr history)
    rw [check,done]
    exact trace

theorem computed_allocation {p : Program} {strict a b s w d v obj}
    (init : p.setup = .computed a b s w d v obj) (ok : Effects strict p) :
    ∃ h t, prepare p.setup = some h ∧ Sequence h p.actions t ∧ t.nodes.length = 6 := by
  obtain ⟨h,t,setup,trace,ok⟩ := ok
  rw [init,observed,Bool.and_eq_true] at ok
  exact ⟨h,t,setup,trace,of_decide_eq_true ok.1⟩

end JsProof.Test262.ChainKey
