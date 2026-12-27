import Test262DataViewPrimitiveRun

/-! Each closed assertion gets fresh coercion state. Its data block
and view are the same as in every other assertion. The only writes
are the setup writes. Every assertion must finish successfully. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewPrimitive
open Objects DataViews
open DataViewBytes (World Event)

abbrev Evidence := List (Reply × Event)

def run (w : World) (id : ObjectId) : List Test → Option Evidence
  | [] => some []
  | t :: ts => do
    let e ← perform w id t
    return e :: (← run w id ts)

inductive Executes (w : World) (id : ObjectId) : List Test → Evidence → Prop where
  | nil : Executes w id [] []
  | cons : Performed w id t r e → Executes w id ts more →
      Executes w id (t :: ts) ((r,e) :: more)

def check (p : Program) : Bool :=
  !p.tests.isEmpty && (do
    let (_,w) ← DataViewBytes.run {} (setup p)
    let id ← w.scope.target p.scope.view
    let _ ← DataViewTable.slots w.scope.heap id
    run w id p.tests).isSome

structure Verified (p : Program) (writes : List Event) (w : World) (id : ObjectId)
    (evidence : Evidence) : Prop where
  tests : p.tests.isEmpty = false
  prepared : DataViewBytes.Runs {} (setup p) writes w
  target : w.scope.target p.scope.view = some id
  slot : ∃ v, DataViewTable.slots w.scope.heap id = some v
  all : Executes w id p.tests evidence

variable {w : World} {id : ObjectId} {ts : List Test} {evidence : Evidence}
  {p : Program} {events : List Event} {t : Test} {r : Reply} {e : Event}

theorem run_iff : run w id ts = some evidence ↔ Executes w id ts evidence := by
  constructor
  · induction ts generalizing evidence with
    | nil => intro ok;cases ok;exact .nil
    | cons _ _ ih =>
      intro ok
      obtain ⟨⟨_,_⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,tail,done⟩ := Assign.bind_some_iff.mp rest
      cases done;exact .cons (perform_iff.mp step) (ih tail)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih => rw [run,perform_iff.mpr first,ih];rfl

theorem verified_iff : check p = true ↔
    ∃ events w id evidence, Verified p events w id evidence := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨has,ok⟩
    cases start : DataViewBytes.run {} (setup p) with
    | none => rw [start] at ok;cases ok
    | some pair =>
      obtain ⟨events,h⟩ := pair
      rw [start] at ok
      dsimp only [Bind.bind,Option.bind] at ok
      cases target : h.scope.target p.scope.view with
      | none => rw [target] at ok;cases ok
      | some i =>
        rw [target] at ok
        dsimp only at ok
        cases seen : DataViewTable.slots h.scope.heap i with
        | none => rw [seen] at ok;cases ok
        | some slot =>
          rw [seen] at ok
          dsimp only at ok
          cases result : run h i p.tests with
          | none => rw [result] at ok;cases ok
          | some xs =>
            exact ⟨events,h,i,xs,has,DataViewBytes.run_iff.mp start,target,⟨_,seen⟩,
              run_iff.mp result⟩
  · rintro ⟨_,_,_,_,proof⟩
    obtain ⟨_,slot⟩ := proof.slot
    refine ⟨proof.tests,?_⟩
    rw [DataViewBytes.run_iff.mpr proof.prepared]
    dsimp only [Bind.bind,Option.bind]
    rw [proof.target]
    dsimp only
    rw [slot]
    dsimp only
    rw [run_iff.mpr proof.all]
    rfl

theorem Verified.unique (left : Verified p events w id evidence)
    {events' w' id' evidence'} (right : Verified p events' w' id' evidence') :
    events = events' ∧ w = w' ∧ id = id' ∧ evidence = evidence' := by
  obtain ⟨rfl,rfl⟩ := left.prepared.unique right.prepared
  cases Option.some.inj (left.target.symm.trans right.target)
  exact ⟨rfl,rfl,rfl,Option.some.inj ((run_iff.mpr left.all).symm.trans (run_iff.mpr right.all))⟩

theorem Executes.count (ok : Executes w id ts evidence) :
    evidence.length = ts.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Executes.each (ok : Executes w id ts evidence) (seen : (r,e) ∈ evidence) :
    ∃ t ∈ ts, Performed w id t r e := by
  induction ok with
  | nil => cases seen
  | cons first _ ih =>
    cases seen with
    | head => exact ⟨_,.head _,first⟩
    | tail _ rest =>
      obtain ⟨_,mem,eval⟩ := ih rest
      exact ⟨_,.tail _ mem,eval⟩

theorem Performed.read_value {a : Access} {value : Objects.Value} {pick : Encoding}
    (ok : Performed w id t r (.read a value)) (valid : Admits pick w.writes) :
    a.op.write = false ∧ a.op.format.decode (a.span.read (replay pick w.writes)) = value := by
  cases ok with
  | checked _ _ _ seen _ =>
    cases seen with
    | read query eq => exact ⟨query,inspect_exact valid eq⟩

theorem Verified.read_value (ok : Verified p events w id evidence) {a : Access}
    {value : Objects.Value} (seen : (r,Event.read a value) ∈ evidence) :
    a.op.format.decode (a.span.read (replay Update.word w.writes)) = value := by
  obtain ⟨_,_,step⟩ := ok.all.each seen
  exact (step.read_value (canonical (ok.prepared.effects.valid (fun _ absent => by cases absent)))).2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p events w id evidence, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p events w id evidence

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,done⟩

end JsProof.Test262.DataViewPrimitive
