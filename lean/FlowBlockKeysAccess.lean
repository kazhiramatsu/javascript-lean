import FlowAnnexIterationKeys
import FlowClassEditHooks
import FlowLexicalMemory
import FlowLinearIsolate
import Test262BlockKeys

/-!
A stable input heap is enumerated with the original 24-transition
bound. Every key is visited by the supplied effect before the next
cursor transition. Result arrays occupy a separate, mutable realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockKeysComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff done_iff bind_iff unique)
open Values (Text)
open GeneratorMeta (V num)
open Objects (ObjectId Key)
open EditScripts (Realm)
open ForOf.Lexical (Memory Closure)
open BlockKeys (Entry Input text request method initial)
variable {h t u : Realm} {a i n : Nat} {key : Key} {v : V} {x : Input}
  {m cells : Memory} {ks more : List Text} {fs : List Entry} {input : Text}
  {p : BlockKeys.Program} {strict : Bool}

variable {S : Type} {s z : S} {body : Text → Code S Unit}

def enumerate (x : Input) (body : Text → Code S Unit) : Code S (List Text) :=
  AnnexIteration.scan x.heap body 24 (Objects.ForIn.start 0)

theorem enumerate_iff : Trace (enumerate x body) s ks z ↔
    BlockKeys.Enumerated x ks ∧ Trace (AnnexIteration.visits body ks) s () z := by
  rw [Trace,trace_iff,enumerate,AnnexIteration.scan_eq]
  constructor
  · intro ok
    obtain ⟨⟨names,realm⟩,walk,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,path,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    exact ⟨BlockKeys.names_iff.mp (GeneratorMeta.repack walk rfl),store_trace.mpr path⟩
  · rintro ⟨order,steps⟩
    exact GeneratorMeta.repack order.1 (GeneratorMeta.repack (store_trace.mp steps) rfl)

def empty : Code Realm ObjectId :=
  .read fun state =>
    let pair := BlockKeys.empty state
    .write pair.2 (.done pair.1)

theorem empty_iff : Trace empty h a t ↔ a = (BlockKeys.empty h).1 ∧ t = (BlockKeys.empty h).2 := by
  rw [Trace,trace_iff,empty,effect,effect,effect,Option.some.injEq,Prod.mk.injEq]
  exact and_congr eq_comm eq_comm

theorem allocated (ran : Trace empty h a t) :
    h.node a = none ∧ t.node a = some (Objects.Arrays.build (some ArrayScripts.arrayProto) 0 []) ∧
      ArrayScripts.isArray (SearchEffects.project t) a = true := by
  obtain ⟨rfl,rfl⟩ := empty_iff.mp ran
  exact BlockKeys.allocated h

def read (a : ObjectId) (key : Key) : Code Realm V :=
  .read fun h => (Flow.OrdinaryAccess.lookup a key h.nodes.length).bind fun
    | none => .done .undef
    | some ⟨_,.data value _ _ _⟩ => .done value
    | _ => .blocked "result array has an accessor"

theorem read_eq (a key h) :
    effect (read a key) h = (BlockKeys.read h a key).map fun v => (v,h) := by
  rw [read,effect,sequence,BlockKeys.read]
  have located : effect (Flow.OrdinaryAccess.lookup a key h.nodes.length) h =
      (Objects.search h a key h.nodes.length).map (fun hit => (hit,h)) :=
    Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..) h
  rw [located]
  cases Objects.search h a key h.nodes.length with
  | none => rfl
  | some hit =>
    cases hit with
    | none => rfl
    | some f => obtain ⟨_,d⟩ := f; cases d <;> rfl

def expect (a : ObjectId) (k : Key) (v : V) : Code Realm Unit :=
  (read a k).bind fun actual => require (actual = v) (.done ())

theorem expect_iff :
    Trace (expect a key v) h () t ↔ BlockKeys.read h a key = some v ∧ h = t := by
  rw [expect,bind_iff]
  constructor
  · rintro ⟨actual,m,got,path⟩
    rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at path
    obtain ⟨rfl,_,rfl⟩ := path
    rw [Trace,trace_iff,read_eq] at got
    cases hit : BlockKeys.read h a key <;> rw [hit] at got <;> cases got
    exact ⟨rfl,rfl⟩
  · rintro ⟨got,rfl⟩
    refine ⟨v,h,?_,Flow.VM.execution_iff.mpr
      (require_iff.mpr ⟨rfl,Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩⟩)⟩
    rw [Trace,trace_iff,read_eq,got];rfl

end JsProof.Test262.BlockKeysComposition
