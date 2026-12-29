import Test262IteratorProposalPlainBody

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalPlain
open Objects
open IteratorTrace (Memory data)
open IteratorProposal (Method)
open IteratorProposalStream (lookup resolved launch Launched launched)
open IteratorProposalDirect (Arguments invoke Invoked invoked)
open IteratorProposalGetter (receiver record)
open IteratorProposalClosing (readAt)
open IteratorProposalInterleave (Command)
open GeneratorMeta (V key guarded)

inductive Query where
  | search (target : ArrayScripts.Constant) (expected : Bool)
  | grouped (m : Method) (width : Nat) (commands : List Command)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Body
  query : Query
  before : Nat := 0
  after : Nat := 1
  deriving Repr, Lean.ToExpr

def args (n : ArrayScripts.Constant) : Arguments := ⟨.includes,.constant n,none⟩

def equals (b : Bool) : Objects.Completion V → Bool
  | .normal (.primitive (.flag r)) => decide (r = b)
  | _ => false

theorem equal {b c} (ok : equals b c = true) : c = .normal (.primitive (.flag b)) := by
  cases c with
  | normal x =>
    cases x with
    | primitive d =>
      cases d with
      | flag r => rw [of_decide_eq_true (show decide (r = b) = true from ok)]
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

def execute (b : Body) (h : Memory) : Query → Option Memory
  | .search n hit => do
    guard (IteratorProposalStream.lookup h receiver .includes (!b.early))
    let (status,t) ← invoke (ops b) h (.object receiver) (!b.early) (args n)
    guard (equals hit status)
    return t
  | .grouped m width commands => do
    let (f,t) ← launch (ops b) h receiver m (!b.early) width
    run (ops b) f t commands

def Executed (b : Body) (h t : Memory) : Query → Prop
  | .search n hit =>
    (b.early = true → readAt h (key "includes") receiver Method.includes.id) ∧
    Invoked (ops b) h (.object receiver) (!b.early) (args n) (.normal (.primitive (.flag hit)),t)
  | .grouped m width commands =>
    ∃ f s, Launched (ops b) h receiver m (!b.early) width f s ∧ Steps (ops b) f s commands t

theorem executed {b h q t} (ok : execute b h q = some t) : Executed b h t q := by
  cases q with
  | search n hit =>
    rw [execute] at ok
    obtain ⟨_,found,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨status,u⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,answer,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    have same : status = .normal (.primitive (.flag hit)) := equal (guarded answer)
    subst status
    exact ⟨fun isDirect => resolved (guarded found) (by rw [isDirect]; rfl),invoked ran⟩
  | grouped m width commands =>
    rw [execute] at ok
    obtain ⟨⟨f,u⟩,started,finished⟩ := Assign.bind_some_iff.mp ok
    exact ⟨f,u,launched started,ran finished⟩

def check (p : Program) : Bool :=
  match execute p.source (home p.source) p.query with
  | none => false
  | some t =>
    match read t with
    | none => false
    | some counter =>
      decide ((data t).invalid = false ∧ p.before = 0 ∧ p.after = 1 ∧ counter.gets = .ofNat 1)

def Verified (p : Program) :=
  Iteration.Captured (ops p.source) (home p.source) receiver
    (.normal record,state p.source (home p.source)) ∧
  ∃ t c d, read (home p.source) = some c ∧ c.gets = .ofNat p.before ∧
    Executed p.source (home p.source) t p.query ∧ (data t).invalid = false ∧
    read t = some d ∧ d.gets = .ofNat p.after ∧ d.gets = .ofNat 1

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases runAt : execute p.source (home p.source) p.query with
  | none => rw [runAt] at ok; cases ok
  | some t =>
    rw [runAt] at ok
    dsimp only at ok
    cases got : read t with
    | none => rw [got] at ok; cases ok
    | some counter =>
      rw [got] at ok
      dsimp only at ok
      obtain ⟨sound,before,after,count⟩ := of_decide_eq_true ok
      refine ⟨(created p.source).2.1,t,⟨.ofNat 0,.ofNat 0⟩,counter,rfl,?_,executed runAt,
        sound,got,?_,count⟩
      · rw [before]
      · rw [after]; exact count

end JsProof.Test262.IteratorProposalPlain
