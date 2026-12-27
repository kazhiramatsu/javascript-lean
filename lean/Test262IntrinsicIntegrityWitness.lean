import Test262IntrinsicIntegrity

/-!
Every admissible Script has a consistent partial layout. Only queried slots,
receiver identity and extensibility are represented in this witness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicIntegrity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntrinsicOwn (HasSlot slot Reads reads)

def scope (p : Program) : Object :=
  match p.use.binding with
  | some x => ({} : Object).put (key x) (slot .undef)
  | none => {}

def root (p : Program) : Object :=
  match p.subject.root with
  | some name => (scope p).put (key name) (.data (.object 1) true false true)
  | none => scope p

def callable : Object :=
  {prototype := some 2,properties := [(key "prototype",.data (.object 2) false false false)]}

def proto : Object :=
  {properties := [(key "constructor",.data (.object 1) true false true)]}

def exampleHeap (p : Program) : Heap Unit := ⟨[root p,callable,proto],()⟩

theorem root_open (p : Program) : Open (exampleHeap p) 0 := by
  refine ⟨root p,rfl,?_⟩
  rw [root,scope]
  cases p.subject.root <;> cases p.use.binding <;> rfl

theorem example_vars {p : Program} (admitted : p.admissible = true) :
    Declared (exampleHeap p) 0 p.use := by
  intro x localName
  refine ⟨root p,rfl,?_⟩
  rw [root,scope,localName]
  cases r : p.subject.root with
  | none => exact Object.own_put _ _ _
  | some name =>
    have sep := (Bool.and_eq_true_iff.mp admitted).2
    rw [localName,r] at sep
    have diff : key name ≠ key x := of_decide_eq_true sep
    exact (Object.own_put_other _ (Ne.symm diff) _).trans (Object.own_put _ _ _)

theorem example_root {p : Program} {name} (r : p.subject.root = some name) :
    Reads (exampleHeap p) 0 (key name) (.object 1) := by
  refine reads (o := root p) (w := true) (e := false) (c := true) rfl ?_
  rw [root,r]
  exact Object.own_put _ _ _

theorem inhabited (p : Program) :
    ∃ v, Resolved (exampleHeap p) 0 p.subject v ∧ Live (exampleHeap p) v := by
  have registration := @example_root p
  cases site : p.subject with
  | global => exact ⟨_,.global,root_open p⟩
  | scalar => exact ⟨_,.scalar,True.intro⟩
  | intrinsic x =>
    exact ⟨.object 1,.intrinsic (registration (name := x) (by rw [site];rfl)),callable,rfl,rfl⟩
  | prototype x =>
    have prop : Reads (exampleHeap p) 1 (key "prototype") (.object 2) :=
      reads (o := callable) (w := false) (e := false) (c := false) rfl rfl
    exact ⟨.object 2,.prototype (registration (name := x) (by rw [site];rfl)) prop,proto,rfl,rfl⟩
  | functionCtor =>
    exact ⟨.object 1,.functionCtor (registration (name := "Function") (by rw [site];rfl))
      (inherited (fn := callable) (proto := proto) (parent := 2) rfl rfl rfl rfl rfl),
      callable,rfl,rfl⟩

theorem Program.Success.realized {p : Program} (ok : p.Success) :
    ∃ v, Resolved (exampleHeap p) 0 p.subject v ∧ Live (exampleHeap p) v ∧
      Declared (exampleHeap p) 0 p.use ∧ Ran (exampleHeap p) 0 p.api v p.use := by
  obtain ⟨v,path,ready⟩ := inhabited p
  exact ⟨v,path,ready,example_vars ok.1,ok.2.2 Unit _ 0 v path ready (example_vars ok.1)⟩
end JsProof.Test262.IntrinsicIntegrity
