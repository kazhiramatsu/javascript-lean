import Test262IteratorProposalRealm

/-! Keep absence, callability and constructibility separate. The
method table supplies callable identities. The prototype query uses
the ordinary internal method on the resolved function object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalSurface
open Objects
open IteratorProposal (Method table initial)
open IteratorShape (functionProto)
open IteratorTrace (root)

def methodAt (i : ObjectId) : Option Method :=
  if i == Method.includes.id then some .includes
  else if i == Method.chunks.id then some .chunks
  else if i == Method.windows.id then some .windows
  else none

theorem recovered (m : Method) : methodAt m.id = some m := by cases m <;> rfl

def resolve (i : ObjectId) : Option Constructors.Callable := do
  let m ← methodAt i
  return .method (← Constructors.lookup table ["Iterator","prototype",m.name])

theorem resolved (m : Method) :
    Constructors.Binds table ["Iterator","prototype",m.name] m.entry ∧
    resolve m.id = some (.method m.entry) ∧
    ¬ Constructors.Constructible (.method m.entry) := by
  have hit : Constructors.lookup table ["Iterator","prototype",m.name] = some m.entry := by
    cases m <;> rfl
  refine ⟨Constructors.lookup_iff.mp hit,?_,Constructors.method_not_constructor _⟩
  rw [resolve,recovered]
  change (Constructors.lookup table ["Iterator","prototype",m.name]).bind _ = _
  rw [hit]
  rfl

theorem prototype (m : Method) :
    Lineage.direct initial m.id = some (.normal (.object functionProto),initial) := by
  obtain ⟨_,_,_,node,parent⟩ := IteratorProposal.bound m
  apply Lineage.direct_iff.mpr
  refine ⟨_,node,?_⟩
  rw [parent]
  rfl

inductive Query where
  | typeof (s : Values.Text)
  | proto (function : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  method : Method
  query : Query
  deriving Repr, Lean.ToExpr

def expectedId (function : Bool) := if function then functionProto else root

def check (p : Program) :=
  match p.query with
  | .typeof s => (resolve p.method.id).isSome && decide (s = Assignments.ascii "function")
  | .proto fn =>
    match Lineage.direct initial p.method.id with
    | some (.normal (.object i),_) => decide (i = expectedId fn)
    | _ => false

def Verified (p : Program) :=
  IteratorProposal.Bound p.method ∧
  Constructors.Binds table ["Iterator","prototype",p.method.name] p.method.entry ∧
  resolve p.method.id = some (.method p.method.entry) ∧
  ¬ Constructors.Constructible (.method p.method.entry) ∧
  match p.query with
  | .typeof s => s = Assignments.ascii "function"
  | .proto fn =>
    Lineage.direct initial p.method.id = some (.normal (.object (expectedId fn)),initial)

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨m,q⟩ := p
  obtain ⟨binds,found,noNew⟩ := resolved m
  refine ⟨IteratorProposal.bound m,binds,found,noNew,?_⟩
  cases q with
  | typeof => exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  | proto fn =>
    unfold check at ok
    dsimp only at ok
    rw [prototype] at ok
    have eq : functionProto = expectedId fn := of_decide_eq_true ok
    change Lineage.direct initial m.id = some (.normal (.object (expectedId fn)),initial)
    rw [← eq]
    exact prototype m

end JsProof.Test262.IteratorProposalSurface
