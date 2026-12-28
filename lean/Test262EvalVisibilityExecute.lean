import Test262EvalVisibilityParse

/-!
PerformEval and EvalDeclarationInstantiation select the declaration owner. For the ordinary projected chain, validate that the RHS initializer writes that same owner and the resulting binding contains the observed value. Private writes leave all non-eval slots and global properties untouched.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalVisibility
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
open EvalCells (Store Heap Scope inside top nested enter localId localFrame outer evalId root
  FunctionBody readValue absent context gate destination owner instantiate writeVar)

def testcase : Store :=
  let (f,s) := EvalCells.function {} "testcase" .empty
  let g := s.script.globals.put (key "testcase") (.data f true true false)
  {s with script := {s.script with globals := g}}

def start (p : Scenario) : Option Store :=
  match p.test with
  | .compareTypes .. => ({} : Store).declare "typeofInside"
  | .privateFn _ => some testcase
  | .nestedVar n _ _ => some (testcase.reserve outer p.body.name (num n))
  | .globalVar n _ => do
    let s ← testcase.declare p.body.name
    s.publish p.body.name (num n)
  | .distinct n _ _ => some (({} : Store).reserve localId p.body.name (num n))
  | .strictWrite _ => some {}
  | .noLeak => do
    let s : Store := {}
    guard (absent s top p.body.name)
    pure s

def assign (b : Body) (d : Destination) (s : Store) : Option Store :=
  match b.code with
  | .fn _ => some s
  | .binding n => writeVar s d b.name (num n)

def reflects (c : Code) (s : Store) (v : V) :=
  match c with
  | .fn _ => decide (AnnexEval.evaluate s.script v .functionType = some (str "function"))
  | .binding n => decide (v = num n)

def complete (b : Body) :=
  if b.directive then EvalResult.Completion.normal (str "use strict") else .empty

def evaluate (test : Test) (direct strict : Bool) (b : Body) (s : Store) :
    Option (EvalResult.Completion × Store) := do
  let d := destination test.localCall direct strict
  guard (gate test.localCall direct strict s b.name b.code.function = .ready d)
  let t ← instantiate d s b.name b.code.function
  let chain := enter direct test.scope
  let h ← WithEval.claim (context b.name strict) chain (owner d) t.heap
  guard (EvalCells.sameHeap h t.heap)
  let u ← assign b d t
  let v ← readValue u chain (owner d) b.name
  guard (reflects b.code u v)
  pure (complete b,u)

def engine (test : Test) : Engine Body Store := ⟨decode,evaluate test⟩

structure Evaluated (test : Test) (direct strict : Bool) (b : Body)
    (s t u : Store) (v : V) : Prop where
  ready : gate test.localCall direct strict s b.name b.code.function =
    .ready (destination test.localCall direct strict)
  installed : instantiate (destination test.localCall direct strict) s b.name b.code.function = some t
  resolved : Env.Resolves (context b.name strict) t.heap (enter direct test.scope)
    (.normal (some (owner (destination test.localCall direct strict))),t.heap)
  wrote : assign b (destination test.localCall direct strict) t = some u
  cell : readValue u (enter direct test.scope) (owner (destination test.localCall direct strict))
    b.name = some v
  visible : reflects b.code u v = true

theorem evaluate_iff {test direct strict b s c u} :
    evaluate test direct strict b s = some (c,u) ↔
    c = complete b ∧ ∃ t v, Evaluated test direct strict b s t u v := by
  constructor
  · intro ok
    obtain ⟨_,ready,ok⟩ := unpack ok
    obtain ⟨t,installed,ok⟩ := unpack ok
    obtain ⟨h,claim,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,assigned,ok⟩ := unpack ok
    obtain ⟨v,read,ok⟩ := unpack ok
    obtain ⟨_,visible,ok⟩ := unpack ok
    cases ok
    rw [EvalCells.same_iff.mp (allowed same)] at claim
    exact ⟨rfl,t,v,allowed ready,installed,WithEval.claim_iff.mp claim,assigned,read,allowed visible⟩
  · rintro ⟨rfl,t,v,w⟩
    exact repack (permit w.ready) (repack w.installed (repack (WithEval.claim_iff.mpr w.resolved)
      (repack (permit (EvalCells.same_iff.mpr rfl)) (repack w.wrote
        (repack w.cell (repack (permit w.visible) rfl))))))

theorem Evaluated.private_frame {test direct b s t u v}
    (ok : Evaluated test direct true b s t u v) :
    u.script.globals = s.script.globals ∧
    ∀ i x, i ≠ evalId → EvalCells.fetch ⟨i,x⟩ u.memory = EvalCells.fetch ⟨i,x⟩ s.memory := by
  have inst := ok.installed
  have wrote := ok.wrote
  rw [EvalCells.strict_destination] at inst wrote
  obtain ⟨g,cells⟩ := EvalCells.private_globals inst
  rw [assign] at wrote
  cases h : b.code with
  | fn f =>
    rw [h] at wrote
    cases wrote
    exact ⟨g,cells⟩
  | binding n =>
    rw [h] at wrote
    obtain ⟨unchanged,frame⟩ := EvalCells.private_assignment wrote
    exact ⟨by rw [unchanged,g],fun i x ne => (frame i x ne).trans (cells i x ne)⟩

theorem Evaluated.indirect_frame {test b s t u v}
    (ok : Evaluated test false false b s t u v) : u.memory = s.memory := by
  have inst := ok.installed
  have wrote := ok.wrote
  rw [EvalCells.sloppy_destination.2.2] at inst wrote
  have before := EvalCells.global_frame inst
  rw [assign] at wrote
  cases h : b.code with
  | fn f => rw [h] at wrote; cases wrote; exact before
  | binding n =>
    rw [h] at wrote
    obtain ⟨_,_,done⟩ := unpack wrote
    cases done
    exact before

theorem Evaluated.numeric {test direct strict b s t u v n}
    (ok : Evaluated test direct strict b s t u v) (code : b.code = .binding n) :
    v = num n := by
  have check := ok.visible
  rw [code,reflects] at check
  exact of_decide_eq_true check

end JsProof.Test262.EvalVisibility
