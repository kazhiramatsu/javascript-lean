import Test262EvalCellsMemory

/-!
Real object and environment lookup for the projected mutable names. A missing binding raises a new ReferenceError whose constructor is read on its prototype. An unsupported lookup fails outside the modeled completion domain.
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

abbrev Scope := List Env.Record
abbrev Heap := Objects.Heap Memory

def outer := 0
def localId := 1
def evalId := 2
def callId := 3
def root := Env.Record.object globalId false
def localFrame := Env.Record.frame localId
def top : Scope := [root]
def inside : Scope := [localFrame,root]
def nested : Scope := [localFrame,.frame outer,root]
def enter (direct : Bool) (chain : Scope) : Scope :=
  .frame evalId :: (if direct then chain else top)

def ctor := globalId+1
def proto := globalId+2
def errorPrototype : Object := {properties := [hidden "constructor" (.object ctor) true]}
def errorObject : Object := {prototype := some proto}

def realm : AnnexEval.State :=
  let s := AnnexOverwrite.realm
  let h := (s.functions.fresh .ctor (fn 1 "ReferenceError" 1 [link proto false])).2
  {s with functions := (h.fresh .plain errorPrototype).2}

structure Store where
  script : AnnexEval.State := realm
  memory : Memory := []

def Store.heap (s : Store) : Heap :=
  ⟨(view s.script).nodes,s.memory⟩

theorem intrinsic :
    ({} : Store).heap.node proto = some errorPrototype ∧
    ({} : Store).heap.node ctor = some (fn 1 "ReferenceError" 1 [link proto false]) ∧
    realm.functions.role ctor = .ctor := ⟨rfl,rfl,rfl⟩

def Store.reserve (s : Store) (frame : Nat) (x : String) (v : V) : Store :=
  {s with memory := put ⟨frame,x⟩ ⟨v,false⟩ s.memory}

def Store.bind (s : Store) (frame : Nat) (x : String) (v : Option V) : Store :=
  {s with memory := install ⟨frame,x⟩ v s.memory}

def Store.publish (s : Store) (x : String) (v : V) : Option Store := do
  let t ← EvalGlobal.write s.script x v
  pure {s with script := t}

def Store.declare (s : Store) (x : String) : Option Store := do
  let t ← EvalGlobal.declare s.script x false
  pure {s with script := t}

def reference (h : Heap) : V × Heap :=
  let (i,t) := h.allocate errorObject
  (.object i,t)

theorem reference_fresh (h : Heap) :
    ∃ i, (reference h).1 = .object i ∧ h.node i = none ∧
      (reference h).2.node i = some errorObject ∧
      (reference h).2.extra = h.extra ∧
      ∀ j o, h.node j = some o → (reference h).2.node j = some o :=
  ⟨_,rfl,Objects.Heap.allocate_fresh h errorObject,Objects.Heap.node_allocate h errorObject,rfl,
    fun _ _ hit => Objects.Heap.allocate_preserves hit _⟩

def context (x : String) (strict := false) : Env.Context Memory :=
  {WithEval.context Memory x strict with
    load := fun h i => (fetch ⟨i,x⟩ h.extra).map Cell.value
    store := fun h i v => do
      let t ← assign ⟨i,x⟩ v h.extra
      pure (.normal (),{h with extra := t})
    referenceError := reference}

def sameHeap (h t : Heap) := decide (h.nodes = t.nodes) && decide (h.extra = t.extra)

theorem same_iff {h t} : sameHeap h t = true ↔ h = t := by
  rw [sameHeap,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  cases h
  cases t
  exact ⟨fun ⟨a,b⟩ => by cases a; cases b; rfl,fun eq => by cases eq; exact ⟨rfl,rfl⟩⟩

def readValue (s : Store) (chain : Scope) (owner : Env.Record) (x : String) : Option V := do
  let (v,t) ← WithEval.fetch (context x) chain owner s.heap
  guard (sameHeap t s.heap)
  pure v

theorem read_iff_value {s chain owner x v} : readValue s chain owner x = some v ↔
    ∃ t, Env.Resolves (context x) s.heap chain (.normal (some owner),t) ∧
      Env.read (context x) t (some owner) = some (.normal (owner,v),s.heap) := by
  constructor
  · intro ok
    obtain ⟨⟨w,h⟩,read,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    cases same_iff.mp (allowed same)
    exact WithEval.fetch_iff.mp read
  · intro ok
    exact repack (WithEval.fetch_iff.mpr ok) (repack (permit (same_iff.mpr rfl)) rfl)

def absent (s : Store) (chain : Scope) (x : String) :=
  match Env.resolve (context x) s.heap chain with
  | some (.normal none,t) => sameHeap t s.heap
  | _ => false

theorem absent_iff {s chain x} : absent s chain x = true ↔
    Env.Resolves (context x) s.heap chain (.normal none,s.heap) := by
  rw [absent,← Env.resolve_iff]
  constructor
  · intro h
    split at h
    · rename_i t found
      cases same_iff.mp h
      exact found
    · cases h
  · intro h
    rw [h]
    exact same_iff.mpr rfl

def missing (s : Store) (chain : Scope) (x : String) : Option Heap := do
  guard (absent s chain x)
  let (.throwValue (.object i),h) ← Env.read (context x) s.heap none | none
  let (.normal c,k) ← Objects.get (context x).calls h i (key "constructor") (.object i)
    h.nodes.length | none
  guard (c = .object ctor)
  guard (sameHeap k h)
  pure h

structure Missing (s : Store) (chain : Scope) (x : String) (h : Heap) : Prop where
  unresolved : Env.Resolves (context x) s.heap chain (.normal none,s.heap)
  issued : h = (reference s.heap).2
  raised : ∃ i, Env.read (context x) s.heap none = some (.throwValue (.object i),h) ∧
    Objects.Get (context x).calls h i (key "constructor") (.object i)
      h.nodes.length (.normal (.object ctor),h)

theorem missing_iff {s chain x h} : missing s chain x = some h ↔ Missing s chain x h := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨⟨c,t⟩,raised,ok⟩ := unpack ok
    cases raised
    obtain ⟨⟨c,t⟩,got,ok⟩ := unpack ok
    cases c with
    | normal v =>
      obtain ⟨_,constructor,ok⟩ := unpack ok
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      cases allowed constructor
      cases same_iff.mp (allowed same)
      exact ⟨absent_iff.mp (allowed a),rfl,_,rfl,Objects.get_iff.mpr got⟩
    | _ => cases ok
  · intro ok
    obtain ⟨i,raised,got⟩ := ok.raised
    exact repack (permit (absent_iff.mpr ok.unresolved)) (repack raised
      (repack (Objects.get_iff.mp got) (repack (permit rfl) (repack (permit (same_iff.mpr rfl)) rfl))))

end JsProof.Test262.EvalCells
