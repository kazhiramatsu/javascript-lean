import Test262DateTableExample
import ObjectBoxing

/-!
UTC host, as in DateGetter. Object construction with an existing Date
returns the very same object and heap. Both inherited method calls
resolve on that identity and read the very same internal epoch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateObjectIdentity
open Objects Objects.Dates

structure Program where
  year : Nat
  month : Nat
  expectedYear : Nat
  expectedMonth : Nat
  deriving Repr, Lean.ToExpr

def Program.input (p : Program) : Dates.Input :=
  .fields {year := p.year, month := p.month}

def yearly := Method.get false .fullYear
def monthly := Method.get false .month

def check (p : Program) : Bool :=
  match p.input.eval with
  | none => false
  | some e =>
    decide (readUTC yearly e = some (.finite p.expectedYear)) &&
    decide (readUTC monthly e = some (.finite p.expectedMonth))

variable {S : Type}

def Observed (r : DateTable.Table) (w : World S) (i : ObjectId) (e : Epoch)
    (m : Method) (x : Nat) : Prop :=
  DateTable.Invoked r m w i ∧ enter w (.object i) [] (getter m) = some (.normal (.finite x),w) ∧
    ReadUTC m e (.finite x)

def Execution (p : Program) (box : Boxing.Realm S) (r : DateTable.Table) (w : World S) : Prop :=
  ∃ e i t, Construct p.input e ∧ DateRealm.Created r.realm w e i t ∧
    Boxing.Executes box t.heap .construct (.object i) ⟨.normal i,t.heap,[]⟩ ∧
    Observed r t i e yearly p.expectedYear ∧ Observed r t i e monthly p.expectedMonth

theorem execution {p} (ok : check p = true) (box : Boxing.Realm S) {r : DateTable.Table}
    {w : World S} (live : DateTable.Ready r w) : Execution p box r w := by
  unfold check at ok
  cases got : p.input.eval with
  | none => rw [got] at ok;cases ok
  | some e =>
    rw [got] at ok
    obtain ⟨y,m⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨built,valid⟩ := construct got
    obtain ⟨i,t,made⟩ := DateRealm.create live.base valid
    have ready := live.preserved made.extendsOld
    exact ⟨e,i,t,built,made,Boxing.run_iff.mp (Boxing.direct_object box t.heap i).2.1,
      ⟨DateTable.invoked ready (m:=yearly) rfl made.holds.node,
        same_heap made.holds.slot (of_decide_eq_true y)⟩,
      ⟨DateTable.invoked ready (m:=monthly) rfl made.holds.node,
        same_heap made.holds.slot (of_decide_eq_true m)⟩⟩

def model : Boxing.Realm Unit := ⟨0,fun _ => none,fun s _ _ => s⟩

def Verified (p : Program) : Prop :=
  Execution p model DateTable.Example.table (DateTable.Example.world ()) ∧
  ∀ {S : Type} (box : Boxing.Realm S) (r : DateTable.Table) (w : World S),
    DateTable.Ready r w → Execution p box r w

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨execution ok model (DateTable.Example.ready ()),fun b _ _ live => execution ok b live⟩

end JsProof.Test262.DateObjectIdentity
