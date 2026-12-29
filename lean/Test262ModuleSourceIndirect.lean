import Test262ModuleSourceThrows

/-!
Two ways to ask a JavaScript Source Text Module Record for its missing
[[ModuleSource]]. A direct dynamic source import stops at the source
continuation. A regular import of a forwarding module reaches static
initialization and fails there. Neither case runs the dependency.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceIndirect
open ModuleSourceBinding (location)
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take)
open ModuleSourceAwait.Read (beginTest finish)
open ModuleSourceRealm.Read (ending)
open ModuleSourceBinding.Read (Parsed parsed)
open Modules (File)
open DynamicSource (Host Response)

structure Invocation where
  expected : String
  path : String
  deriving Repr

structure Program where
  direct : Invocation
  indirect : Invocation
  deriving Repr

structure Import where
  alias : String
  path : String
  deriving Repr

namespace Read

def assertion (source : Bool) (ts : Tokens) : Option (Invocation × Tokens) := do
  let ⟨.word error,_⟩ :: t ← take [.word "await",.word "assert",.dot,.word "throwsAsync",.lp] ts
    | none
  let ⟨.arrow,false⟩ :: t ← take [.comma,.lp,.rp] t | none
  let t ← if source then take [.word "import",.dot,.word "source",.lp] t
    else take [.word "import",.lp] t
  let ⟨.str path,_⟩ :: ⟨.rp,_⟩ :: t := t | none
  return (⟨error,← Modules.Parse.ascii path⟩,← ending t)

def script (ts : Tokens) : Option Program := do
  let (a,t) ← assertion true (← beginTest ts)
  let (b,t) ← assertion false t
  finish t
  return ⟨a,b⟩

def dependency (ts : Tokens) : Option Import := do
  let ⟨.word x,_⟩ :: t ← take [.word "import",.word "source"] ts | none
  guard (Realm.available x)
  let (path,[]) ← ModuleSourceBinding.Read.fromFile t | none
  return ⟨x,path⟩

def decode (s : String) : Option Program := do script (← Runtime.tokenize false s)

def Reads (strict : Bool) (s : String) (p : Program) : Prop :=
  Negative.Imports.Permitted strict (DynamicDormant.phaseSite "source") ∧
    ∃ ts, Runtime.Lex.Scanned true true (bytes s) ts ∧ Runtime.tokenize strict s = some ts ∧
      script ts = some p

theorem decoded {s p} (h : decode s = some p) (strict : Bool) : Reads strict s p := by
  obtain ⟨ts,scan,read⟩ := Objects.Assign.bind_some_iff.mp h
  refine ⟨⟨rfl,.source,.one .ordinary,.value⟩,ts,Runtime.tokenize_sound scan,?_,read⟩
  cases strict
  · exact scan
  · exact (Runtime.tokenize_strict s).trans scan

end Read

-- On the second path, InitializeEnvironment binds the imported name
-- to a module source before any evaluation of the importer can occur.
def staticImport (api : Host σ) (state : σ) (dep : Import) (m : Modules.Record)
    (source : Option Objects.ObjectId) : Option (Response × σ) := do
  let c ← ModuleSourceBinding.bindImport (fun _ => source)
    dep.path (location dep.path) (.named dep.alias)
  match c with
  | .syntaxError => return (.reject .noSource,state)
  | .immutable _ => api.evaluate m state
  | .namespaceObject _ => none

theorem blocked (api : Host σ) (s : σ) (dep : Import) (m : Modules.Record) :
    staticImport api s dep m none = some (.reject .noSource,s) := by
  unfold staticImport
  rw [ModuleSourceBinding.absent (host:=dep.path) (load:=fun _ => none) rfl]
  rfl

def check : List File → Bool
  | [root,bridge,leaf] =>
    match Read.decode root.source,ModuleSourceBinding.Read.parse Read.dependency bridge,
        Modules.javascript leaf.source with
    | some p,some i,some (.valid record) =>
      ModuleSourceBinding.unique [root,bridge,leaf] &&
      decide (p.direct.path = leaf.name) && decide (p.indirect.path = bridge.name) &&
      decide (i.path = leaf.name) && decide (record.requests = []) &&
      decide (p.direct.expected = "SyntaxError") && decide (p.indirect.expected = "SyntaxError")
    | _,_,_ => false
  | _ => false

structure Verified (root bridge leaf : File) (p : Program) (i : Import) (m : Modules.Record) : Prop where
  script : ∀ strict, Read.Reads strict root.source p
  wrapper : Parsed Read.dependency bridge i
  javascript : Modules.javascript leaf.source = some (.valid m)
  unique : ModuleSourceBinding.unique [root,bridge,leaf] = true
  edges : p.direct.path = leaf.name ∧ p.indirect.path = bridge.name ∧ i.path = leaf.name
  closed : m.requests = []
  direct : ∀ (σ : Type) (api : Host σ) (state : σ),
    DynamicSource.continueImport api ⟨m,none⟩ state .source = some (.reject .noSource,state)
  indirect : ∀ (σ : Type) (api : Host σ) (state : σ),
    staticImport api state i m none = some (.reject .noSource,state)
  assertions : ModuleDynamic.Cause.noSource.name = some p.direct.expected ∧
    ModuleDynamic.Cause.noSource.name = some p.indirect.expected
  callbacks : ∀ t, ModuleSourceThrows.Success t

def Pass (files : List File) :=
  ∃ root bridge leaf p i m, files = [root,bridge,leaf] ∧ Verified root bridge leaf p i m

theorem sound {files} (h : check files = true) : Pass files := by
  unfold check at h
  split at h
  next root bridge leaf =>
    split at h
    next p i m read wrapper body =>
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨names,a⟩,b⟩,c⟩,empty⟩,d⟩,e⟩ := h
      exact ⟨root,bridge,leaf,p,i,m,rfl,Read.decoded read,parsed wrapper,body,names,⟨a,b,c⟩,empty,
        fun _ api state => DynamicSource.missing_source api m state,
        fun _ api state => blocked api state i m,
        by rw [d,e]; exact ⟨rfl,rfl⟩,ModuleSourceThrows.all_timings⟩
    next => contradiction
  next => contradiction

end JsProof.Test262.ModuleSourceIndirect
