import Test262ErmLocalNested
import Test262ErmLocalState
import Test262ErmLocalReject

/-!
Stack operations invoked synchronously in regular Scripts, including asynchronous stacks that never initiate disposal. The reentry client alone requires compareArray.js.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLocal
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

def Program.helper : Program → Bool
  | .reenter .. => true
  | _ => false

def initial (k : Family) := ResourceEffect.realm k
def zeroSteps := [stack .sync,ResourceEffect.Op.close "stack" true]

def evaluate : Program → Option World
  | .errors trials => rejectEach trials (initial .async)
  | .transfer a b => transfer a b (initial .async)
  | .empty => do
    let f ← runLocal .sync ["stack"] zeroSteps (initial .sync)
    guard (ResourceStack.load .sync f.heap 2 "undefined" = some .undef)
    some f.heap
  | .getters a b => do
    let t ← checkFlag a (initial .sync)
    checkFlag b t
  | .reenter n expected => reenter n expected (initial .sync)

def Effects (p : Program) (out : World) : Prop :=
  match p with
  | .errors trials => Rejections trials (initial .async) out
  | .transfer a b => Transferred a b (initial .async) out
  | .empty =>
    ∃ start f, frame .sync ["stack"] (initial .sync) = some start ∧
      ResourceEffect.Trace zeroSteps start f ∧ out = f.heap ∧
      ResourceStack.Reads .sync out 2 "undefined" .undef
  | .getters a b => ∃ t, Observed a (initial .sync) t ∧ Observed b t out
  | .reenter n expected => Reentered n expected (initial .sync) out

theorem effects {p out} (ok : evaluate p = some out) : Effects p out := by
  cases p with
  | errors => exact reject_each ok
  | transfer => exact transferred ok
  | reenter => exact reentry_ok ok
  | empty =>
    rw [evaluate] at ok
    obtain ⟨f,body,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,read,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    obtain ⟨start,made,steps⟩ := local_trace body
    exact ⟨start,f,made,steps,rfl,ResourceStack.load_iff.mp (ResourceStack.gate.mp read)⟩
  | getters =>
    rw [evaluate] at ok
    obtain ⟨t,left,right⟩ := Assign.bind_some_iff.mp ok
    exact ⟨t,observed left,observed right⟩

def approved (useHelper : Bool) (p : Program) : Bool :=
  decide (useHelper = p.helper) && (evaluate p).isSome

def Runs (useHelper : Bool) (p : Program) : Prop :=
  useHelper = p.helper ∧ ∃ out, evaluate p = some out ∧ Effects p out

theorem approved_iff {useHelper p} : approved useHelper p = true ↔ Runs useHelper p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,ok⟩
    cases x : evaluate p with
    | none => rw [x] at ok; cases ok
    | some out => exact ⟨h,out,x,effects x⟩
  · rintro ⟨h,out,x,_⟩
    refine ⟨h,?_⟩
    rw [x]
    rfl

def Pass (useHelper strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs useHelper p

theorem verified {raw header body : String} {ts p useHelper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved useHelper p = true) (strict : Bool) :
    Pass useHelper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass useHelper strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved useHelper p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.ErmLocal
