import Test262EvalCellsExecute
import Test262EvalGlobalProbe

/-!
The final invocation uses the escaped closure or a fresh callback. It must raise a reference failure on the exact search chain. Global initial is compared to the saved value before executing the parsed assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalCells
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)

def assertion (p : Program) (s : Store) (v : V) : Bool :=
  match p.body.decl,p.expected with
  | .variableX,n => decide (v = EvalGlobal.scalar n)
  | .functionF _,some n =>
    decide (AnnexEval.evaluate s.script v .functionType = some (str "function")) &&
    decide (AnnexEval.invoke s.script v = some (num n))
  | _,_ => false

def assignmentCheck (p : Program) (s : Store) : Bool :=
  match p.body.change,p.changed with
  | .overwrite _,some n => decide (readValue s top root "postAssignment" = some (num n))
  | .overwrite _,none => false
  | _,_ => p.changed.isNone

def callback (b : Body) (out : ReturnState) : Option (Closure × Store) :=
  match b.change,out.escaped with
  | .deletion,some c => do
    guard (readValue out.store top root "postDeletion" = some (.object c.id))
    pure (c,out.store)
  | .deletion,none => none
  | _,none => some (capture out.store top b.name "")
  | _,_ => none

def invoke (c : Closure) (s : Store) : Option Heap := do
  guard (s.script.functions.role c.id).callable
  missing s (.frame callId :: c.chain) c.name

def run (p : Program) : Option Heap := do
  let s ← start p
  let (.normal _,t) ← evaluate true false p.body ⟨s,none⟩ | none
  let initial ← readValue t.store top root "initial"
  guard (AnnexEval.own t.store.script.globals "initial" = some initial)
  guard (assertion p t.store initial)
  guard (assignmentCheck p t.store)
  guard (absent t.store top p.body.name)
  let (c,u) ← callback p.body t
  invoke c u

structure Evidence (p : Program) (s t u : Store) (initial result : V)
    (out : ReturnState) (c : Closure) (z : Store) (h : Heap) : Prop where
  prior : start p = some s
  steps : Trace p.body s t u initial result out
  read : readValue out.store top root "initial" = some initial
  checked : assertion p out.store initial = true
  second : assignmentCheck p out.store = true
  unrelated : Env.Resolves (context p.body.name) out.store.heap top (.normal none,out.store.heap)
  chosen : callback p.body out = some (c,z)
  callable : (z.script.functions.role c.id).callable = true
  raised : Missing z (.frame callId :: c.chain) c.name h

def Witness (p : Program) (h : Heap) :=
  ∃ s t u a v out c z, Evidence p s t u a v out c z h

theorem run_iff {p h} : run p = some h ↔ Witness p h := by
  constructor
  · intro ok
    obtain ⟨s,ready,ok⟩ := unpack ok
    obtain ⟨⟨_,out⟩,eval,ok⟩ := unpack ok
    obtain ⟨t,u,a,v,rfl,steps⟩ := evaluate_iff.mp eval
    obtain ⟨n,read,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    have saved : AnnexEval.own out.store.script.globals "initial" = some a :=
      repack steps.retained rfl
    have eq : n = a := Option.some.inj ((allowed same).symm.trans saved)
    subst n
    obtain ⟨_,checked,ok⟩ := unpack ok
    obtain ⟨_,second,ok⟩ := unpack ok
    obtain ⟨_,absent,ok⟩ := unpack ok
    obtain ⟨⟨c,z⟩,chosen,ok⟩ := unpack ok
    obtain ⟨_,callable,ok⟩ := unpack ok
    exact ⟨s,t,u,a,v,out,c,z,ready,steps,read,allowed checked,allowed second,
      absent_iff.mp (allowed absent),chosen,allowed callable,missing_iff.mp ok⟩
  · rintro ⟨s,t,u,a,v,out,c,z,w⟩
    have saved : AnnexEval.own out.store.script.globals "initial" = some a :=
      repack w.steps.retained rfl
    exact repack w.prior (repack (evaluate_iff.mpr ⟨t,u,a,v,rfl,w.steps⟩)
      (repack w.read (repack (permit saved) (repack (permit w.checked) (repack (permit w.second)
        (repack (permit (absent_iff.mpr w.unrelated)) (repack w.chosen
          (repack (permit w.callable) (missing_iff.mpr w.raised)))))))))

theorem Evidence.escaped {p s t u initial result out c z h}
    (w : Evidence p s t u initial result out c z h) (d : p.body.change = .deletion) :
    result = .object c.id ∧ c.chain = active ∧ c.name = p.body.name ∧
      z = out.store ∧ fetch ⟨localId,p.body.name⟩ z.memory = none ∧
      Missing z (.frame callId :: active) p.body.name h := by
  obtain ⟨saved,kept,location,name,val,empty,_⟩ := w.steps.deletion d
  have chosen := w.chosen
  rw [callback,d,kept] at chosen
  obtain ⟨_,_,done⟩ := unpack chosen
  cases done
  exact ⟨val,location,name,rfl,empty,by rw [← location,← name]; exact w.raised⟩

theorem Evidence.saved_function {p s t u initial result out c z h n}
    (w : Evidence p s t u initial result out c z h) (fn : p.body.decl = .functionF n) :
    ∃ k, p.expected = some k ∧
      AnnexEval.invoke out.store.script initial = some (num k) := by
  have checked := w.checked
  rw [assertion,fn] at checked
  cases v : p.expected with
  | none => rw [v] at checked; cases checked
  | some k =>
    rw [v] at checked
    exact ⟨k,rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2⟩

def check (p : Program) := (run p).isSome

theorem check_iff {p} : check p = true ↔ ∃ h, Witness p h := by
  constructor
  · intro ok
    cases h : run p with
    | none => rw [check,h] at ok; cases ok
    | some g => exact ⟨g,run_iff.mp h⟩
  · rintro ⟨g,h⟩
    rw [check,run_iff.mpr h]
    rfl

end JsProof.Test262.EvalCells
