import Test262IteratorProposalCall

/-! A throwing getter is installed on Number.prototype between two
calls. A correct primitive rejection does not invoke that getter, even
though a hypothetical number property read would throw the sentinel. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalReceiver
open Objects
open IteratorTrace (Memory Cell root)
open IteratorSurface (globalId)
open IteratorShape (ordinaryFunction functionProto)
open IteratorPlan (hidden staticRead static_get)
open IteratorCrossBrand (objectId Read)
open IteratorProposalCall (Bound bound linked beginCall untouched)
open IteratorProposalValidation (Argument)
open GeneratorMeta (key V guarded)
open Keyed.Constructor (nextKey)
open Iteration.Guard (Context)

def numCtor := IteratorProposal.initial.nodes.length
def numProto := numCtor + 1
def defineFn := numCtor + 2
def poisonFn := numCtor + 3

def initial : Memory :=
  let before := IteratorProposal.initial
  let global := (before.node globalId).getD {}
  let object := (before.node objectId).getD {}
  let h := before.setNode globalId (global.put (key "Number") (hidden numCtor))
  let h := h.setNode objectId (object.put (key "defineProperty") (hidden defineFn))
  {h with nodes := h.nodes ++
    [IteratorPlan.ctorObject numProto (some functionProto),{prototype := some root},ordinaryFunction]}

theorem intrinsics :
    Read initial globalId (key "Object") (.object objectId) ∧
    Read initial objectId (key "defineProperty") (.object defineFn) ∧
    Read initial globalId (key "Number") (.object numCtor) ∧
    Read initial numCtor (key "prototype") (.object numProto) :=
  ⟨static_get rfl,static_get rfl,static_get rfl,static_get rfl⟩

def install : Option Memory := do
  let (fn,h) := initial.allocate ordinaryFunction
  let o ← h.node numProto
  let changed ← Objects.Properties.define o nextKey {getter := some (some fn)}
  return h.setNode numProto changed

def Installed (t : Memory) := ∃ h o changed,
  initial.allocate ordinaryFunction = (poisonFn,h) ∧
  h.node numProto = some o ∧
  Objects.Properties.Applied o nextKey {getter := some (some poisonFn)} changed ∧
  t = h.setNode numProto changed ∧
  changed.own nextKey = some (.accessor (some poisonFn) none false false)

def throwing : Calls Cell := fun _ _ _ h =>
  let fresh := h.allocate {prototype := some root}
  (.throwValue (.object fresh.1),fresh.2)

def Poisoned (t : Memory) :=
  ∀ n : Values.Number, Get throwing t numProto nextKey (.primitive (.number n)) t.nodes.length
    (throwing poisonFn (.primitive (.number n)) [] t)

theorem installed {t} (ok : install = some t) : Installed t ∧ Poisoned t := by
  let h := (initial.allocate ordinaryFunction).2
  let o := (h.node numProto).getD {}
  let changed := (Objects.Properties.define o nextKey {getter := some (some poisonFn)}).getD {}
  have eq : install = some (h.setNode numProto changed) := rfl
  cases Option.some.inj (ok.symm.trans eq)
  exact ⟨⟨h,o,changed,rfl,rfl,Objects.Properties.define_iff.mp rfl,rfl,rfl⟩,
    fun _ => get_iff.mpr rfl⟩

structure Trial where
  method : IteratorProposal.Method
  self : ArrayScripts.Constant
  arg : Argument
  typeError : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  first : Trial
  second : Trial
  deriving Repr, Lean.ToExpr

def checkTrial (h : Memory) (c : Trial) :=
  bound h c.method && c.arg.eval.isSome && c.typeError

def Tested (h : Memory) (c : Trial) :=
  Bound h c.method ∧ c.typeError = true ∧
  ∃ v, c.arg.eval = some v ∧ ∀ ops : Context Cell,
    beginCall ops h c.method [.primitive c.self.value,v] = some (.typeError,h)

theorem tested {h c} (ok : checkTrial h c = true) : Tested h c := by
  obtain ⟨left,err⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨found,yes⟩ := Bool.and_eq_true_iff.mp left
  cases evaluated : c.arg.eval with
  | none => rw [evaluated] at yes; cases yes
  | some v =>
    exact ⟨linked found,err,v,evaluated,fun ops => by rw [beginCall,found]; rfl⟩

def check (p : Program) :=
  checkTrial initial p.first && install.any (fun t => checkTrial t p.second)

def Verified (p : Program) :=
  Tested initial p.first ∧ ∃ t, Installed t ∧ Poisoned t ∧ Tested t p.second

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨first,after⟩ := Bool.and_eq_true_iff.mp ok
  cases eq : install with
  | none => rw [eq] at after; cases after
  | some t =>
    rw [eq] at after
    exact ⟨tested first,t,(installed eq).1,(installed eq).2,tested after⟩

end JsProof.Test262.IteratorProposalReceiver
